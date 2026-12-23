import SynchronousBinary.Six.Analysis.SixUniformTests
import SynchronousBinary.Six.Pencils.SixSpectralResidues
import SynchronousBinary.Six.Clocks.SixMomentCriterion

/-! The unconditional conclusion of the tangent and reconstruction sections: the
specific divided-difference score comparison of `quotient.tex` is false. Thus a
proof of that comparison under six-question equality will finish the separation.
This is *not* an assumption that equality at six implies the comparison. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter
open scoped ComplexOrder CStarAlgebra

private abbrev Labels (I J : Type*) := I ⊕ (J ⊕ Unit)
private def threeSites (I J : Type*) : Labels I J → ℝ := Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) (fun _ => 0))
private def threeWeights {I J : Type*} (a : I → ℝ) (b : J → ℝ) : Labels I J → ℝ := Sum.elim a (Sum.elim b (fun _ => 1))

variable {I J A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]
private def leftRes (a : I → ℝ) (P : Labels I J → A) := ∑ i, a i • P (.inl i)
private def rightRes (b : J → ℝ) (P : Labels I J → A) := ∑ j, b j • P (.inr (.inl j))
private def middleRes (P : Labels I J → A) := P (.inr (.inr ()))

private def linearRes (x t : I → ℝ) (f : ℝ → ℝ) (P : I → A) : A := ∑ i, (t i*f (x i)) • P i

private theorem at_three_sites (a : I → ℝ) (b : J → ℝ) (P : Labels I J → A) (f : ℝ → ℝ) :
    linearRes (threeSites I J) (threeWeights a b) f P = lin3 (leftRes a P) (middleRes P) (rightRes b P) (f (-1)) (f 0) (f 1) := by
  simp only [linearRes, threeSites, threeWeights, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, one_mul, lin3, leftRes, rightRes, middleRes, Finset.smul_sum, smul_smul,
    mul_comm (f (-1)) _, mul_comm (f 1) _]
  abel

private theorem curve_at_three (a : I → ℝ) (b : J → ℝ) (P : Labels I J → A) (s : ℝ) :
    poleOperator (threeSites I J) (threeWeights a b) P s = rationalCurve (leftRes a P) (rightRes b P) (middleRes P) s := by
  simpa only [linearRes, rationalCurve, resCoeff, sub_neg_eq_add, sub_zero, poleOperator] using
    at_three_sites a b P (resCoeff s)

private theorem split_tester {V : Type*} [CStarAlgebra V] (x t : I → ℝ) (P : I → V) (s l m c : ℝ) :
    testOperator x t P ⟨s,l,m,c⟩ = l • linearRes x t (resCoeff s) P +
      m • linearRes x t (fun u => -(resCoeff s u)^2) P + c • 1 := by
  unfold testOperator tangentCoeff linearRes
  dsimp only
  rw [add_comm (c • (1:V))]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _; module

private theorem test_at_three (a : I → ℝ) (b : J → ℝ) (P : Labels I J → A) (s u v l : ℝ) :
    testOperator (threeSites I J) (threeWeights a b) P ⟨s,u,v,-l⟩ =
      u • rationalCurve (leftRes a P) (rightRes b P) (middleRes P) s +
      v • rationalTangent (leftRes a P) (rightRes b P) (middleRes P) s - l • 1 := by
  rw [split_tester, at_three_sites, at_three_sites]
  simp only [resCoeff, rationalCurve, rationalTangent, neg_smul, sub_eq_add_neg, neg_neg, neg_zero, add_zero]

/-- The actual implication in Proposition `pencils`, at the level needed for the
obstruction (compactly supported pencil laws are expressed by all their moments).
The three residues live in the *same* concrete matrix ultraproduct. -/
theorem FamilyComparison.matrix_pencil (h : FamilyComparison) (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b = 0) (hsa : (spectrum ℝ a).Finite) (hsb : (spectrum ℝ b).Finite)
    (hc : IsStarProjection c) : MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) a b c := by
  classical
  obtain ⟨n, wa, pa, hwa, hpa, eqA⟩ := finite_positive_residue a ha hsa
  obtain ⟨k, wb, pb, hwb, hpb, eqB⟩ := finite_positive_residue b hb hsb
  let P : Labels (Fin n) (Fin k) → M.algebra.toStarSubalgebra := Sum.elim pa (Sum.elim pb (fun _ => c))
  have hp (i) : IsStarProjection (P i) := by rcases i with i | (j | _); exact hpa i; exact hpb j; exact hc
  have hw (i) : 0 < threeWeights wa wb i := by rcases i with i | (j | _); exact hwa i; exact hwb j; exact one_pos
  obtain ⟨d, hd, Q, hQ, marg, data⟩ := h.all_tests M P hp (threeSites (Fin n) (Fin k)) (threeWeights wa wb) hw
  let U := hyperfilter ℕ
  let σ := matrixFinitePositiveTrace d hd U
  let ρ := realPartTrace M.trace.toLinearMap
  let ν := realPartTrace σ.toLinearMap
  have hx : 0 ≤ leftRes wa Q := Finset.sum_nonneg fun i _ => smul_nonneg (hwa i).le (hQ _).nonneg
  have hy : 0 ≤ rightRes wb Q := Finset.sum_nonneg fun i _ => smul_nonneg (hwb i).le (hQ _).nonneg
  have hz : IsStarProjection (middleRes Q) := hQ _
  have eA : leftRes wa P = a := eqA
  have eB : rightRes wb P = b := eqB
  have ma (i) : ρ (P i) = ν (Q i) := marg i
  have scalar : PositivePartData ρ ν a b c (leftRes wa Q) (rightRes wb Q) (middleRes Q) := by
    refine ⟨congrArg Complex.re (M.normalized.trans (matrixFiniteTrace_one d hd U).symm), ?_, ?_, ma (.inr (.inr ())), fun s hs => ?_⟩
    · rw [← eA]; simp only [leftRes, map_sum, map_smul, ma]
    · rw [← eB]; simp only [rightRes, map_sum, map_smul, ma]
    · have loc (i : Labels (Fin n) (Fin k)) : s ≠ threeSites _ _ i := by
        rcases i with i | (j | _); exact hs.1; exact hs.2.2; exact hs.2.1
      have sqeq := (data ⟨s,0,0,0⟩ loc).1
      refine ⟨?_, fun u v l => ?_⟩
      · change ρ ((poleOperator _ _ P s)^2) = ν ((poleOperator _ _ Q s)^2) at sqeq
        simpa only [curve_at_three, eA, eB, show middleRes P = c from rfl] using sqeq
      · have lower := (data ⟨s,u,v,-l⟩ loc).2
        change ρ (testOperator _ _ P ⟨s,u,v,-l⟩)⁺ ≤ ν (testOperator _ _ Q ⟨s,u,v,-l⟩)⁺ at lower
        simpa only [test_at_three, eA, eB, show middleRes P = c from rfl] using lower
  have tangent := scalar.tangent (Complex.continuous_re.comp (map_continuous M.trace))
    (Complex.continuous_re.comp (map_continuous σ)) ha.isSelfAdjoint hb.isSelfAdjoint hc.isSelfAdjoint
    hx.isSelfAdjoint hy.isSelfAdjoint hz.isSelfAdjoint
  exact ⟨d, hd, U, Nat.hyperfilter_le_atTop, _, _, _, hx.isSelfAdjoint, hy.isSelfAdjoint, hz.isSelfAdjoint,
    rational_tangent_data_implies_pencil_laws M.trace σ M.cyclic (matrixFiniteTrace_mul_comm d hd U)
      a b c _ _ _ ha hb hc.isSelfAdjoint hx hy hz.isSelfAdjoint hab tangent⟩

/-- An unconditional obstruction for the special (not arbitrary) coefficient
matrices in the manuscript's projection-family score. -/
theorem not_familyComparison : ¬ FamilyComparison := by
  obtain ⟨M,a,b,c,ha,hb,hab,hsa,hsb,hc,hn⟩ := exists_obstructed_pencil
  exact fun H => hn (H.matrix_pencil M a b c ha hb hab hsa hsb hc)

end SynchronousBinary.Six
