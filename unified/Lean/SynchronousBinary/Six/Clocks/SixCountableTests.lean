import SynchronousBinary.Six.Clocks.SixFiniteObservations
import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace

/-! Compactness and projection tests in the simultaneous realization. We keep all
scalar constraints on the common countable matrix moment hull, and use matrices
of a *single* sequence only after imposing all of them. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Set Filter TracialPositivePart
open scoped ComplexOrder CStarAlgebra Topology

private theorem closed_all {X I : Type*} [TopologicalSpace X] (p : I → X → Prop)
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  convert isClosed_iInter h using 1; ext; simp

private theorem countable_observations {I : Type} [Fintype I] [Nonempty I]
    (h : FamilyComparison) (M : FiniteModel) (P : I ⊕ ℕ → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t : I → ℝ) (T : ℕ → TangentTest)
    (ht : ∀ i, 0 < t i) (hm : ∀ j, (T j).mu ≤ 0) (hz : ∀ j i, (T j).site ≠ x i) :
    let src := fun i j => (M.trace (P i*P j)).re
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : I ⊕ ℕ → MatrixFiniteOperatorAlgebra d hd (hyperfilter ℕ)),
      let q := fun i j => (matrixFiniteTrace d hd (hyperfilter ℕ) (Q i*Q j)).re
      (∀ i, IsStarProjection (Q i)) ∧ (∀ i, q (.inl i) (.inl i) = src (.inl i) (.inl i)) ∧
      ∀ j, curveSquare x t (T j).site q = curveSquare x t (T j).site src ∧
        testerValue x t (T j) j src ≤ testerValue x t (T j) j q := by
  classical
  let src := fun i j => (M.trace (P i*P j)).re
  let C (j : ℕ) : Set (Moments (I ⊕ ℕ)) := {q | (∀ i, q (.inl i) (.inl i) = src (.inl i) (.inl i)) ∧
    curveSquare x t (T j).site q = curveSquare x t (T j).site src ∧
    testerValue x t (T j) j src ≤ testerValue x t (T j) j q}
  have hc (j) : IsClosed (C j) := by
    apply IsClosed.inter (closed_all _ (fun i => isClosed_eq (by fun_prop) continuous_const))
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const; unfold curveSquare; fun_prop
    · exact isClosed_le (continuous_const (y := testerValue x t (T j) j src))
        (show Continuous (fun q : Moments (I ⊕ ℕ) => testerValue x t (T j) j q) by unfold testerValue; fun_prop)
  obtain ⟨d, hd, Q, hQ, H⟩ := matrixHull_simultaneous C hc (by
    intro S
    let embed : I ⊕ S → I ⊕ ℕ := Sum.map id Subtype.val
    let back : I ⊕ ℕ → I ⊕ S := Sum.elim Sum.inl
      (fun n => if hn : n ∈ S then .inr ⟨n, hn⟩ else .inl (Classical.choice ‹Nonempty I›))
    let p (k : I ⊕ S) := P (embed k)
    obtain ⟨q, hq, he, hf⟩ := h.finite_observations M p (fun i => hp _) x t (fun j : S => T j)
      (fun k : S => (T k).site) ht (fun j => hm _) (fun j => hz _) (fun k => hz _)
    refine ⟨fun i j => q (back i) (back j), matrixHull_reindex ((matrixApproximable_iff_mem_closure q).mp hq) back, ?_⟩
    intro j hj
    let k : S := ⟨j, hj⟩
    refine ⟨fun i => congrFun he (.inl i), congrFun he (.inr k), ?_⟩
    change testerValue x t (T j) j src ≤ testerValue x t (T j) j (fun u v => q (back u) (back v))
    simpa only [testerValue, back, Sum.elim_inl, Sum.elim_inr, dif_pos hj, p, src, embed, k,
      Sum.map_inl, Sum.map_inr, id_eq] using hf k)
  exact ⟨d, hd, Q, hQ, (H 0).1, fun j => (H j).2⟩

variable {I V : Type*} [Fintype I] [CStarAlgebra V]

def poleOperator (x t : I → ℝ) (P : I → V) (s : ℝ) : V := ∑ i, (t i*resCoeff s (x i)) • P i

def testOperator (x t : I → ℝ) (P : I → V) (T : TangentTest) : V :=
  T.bias • 1 + ∑ i, (t i*tangentCoeff T.site T.lam T.mu (x i)) • P i

lemma testOperator_sa (x t : I → ℝ) (P : I → V) (hp : ∀ i, IsStarProjection (P i)) (T : TangentTest) :
    IsSelfAdjoint (testOperator x t P T) := ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add
      (isSelfAdjoint_sum _ (fun i _ => (IsSelfAdjoint.all _).smul (hp i).isSelfAdjoint))

private theorem eval_square {J : Type*} (τ : V →ₗ[ℝ] ℝ) (P : I ⊕ J → V) (x t : I → ℝ) (s : ℝ) :
    τ ((poleOperator x t (P ∘ Sum.inl) s)^2) = curveSquare x t s (fun i j => τ (P i*P j)) := by
  simp only [poleOperator, curveSquare, sq, Finset.sum_mul, Finset.mul_sum, map_sum,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Function.comp_apply, mul_assoc]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

private theorem eval_tester {J : Type*} (τ : V →ₗ[ℝ] ℝ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (P : I ⊕ J → V) (hp : ∀ i, IsStarProjection (P i)) (x t : I → ℝ) (T : TangentTest) (j : J) :
    τ (P (.inr j)*testOperator x t (P ∘ Sum.inl) T) = testerValue x t T j (fun i j => τ (P i*P j)) := by
  simp only [testOperator, testerValue, mul_add, mul_smul_comm, mul_one, Finset.mul_sum,
    map_add, map_smul, map_sum, smul_eq_mul, Function.comp_apply, (hp _).isIdempotentElem.eq,
    tr (P (.inl _)) (P (.inr j))]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

/-- One matrix model for all members of a prescribed countable list of tangent
tests, starting from divided-difference support comparisons. -/
theorem FamilyComparison.countable_tests {I : Type} [Fintype I] [Nonempty I]
    (h : FamilyComparison) (M : FiniteModel) (P : I → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t : I → ℝ) (T : ℕ → TangentTest)
    (ht : ∀ i, 0 < t i) (hm : ∀ j, (T j).mu ≤ 0) (hz : ∀ j i, (T j).site ≠ x i) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : I → MatrixFiniteOperatorAlgebra d hd (hyperfilter ℕ)),
      let τ := realPartTrace M.trace.toLinearMap
      let σ := realPartTrace (matrixFinitePositiveTrace d hd (hyperfilter ℕ)).toLinearMap
      (∀ i, IsStarProjection (Q i)) ∧ (∀ i, τ (P i) = σ (Q i)) ∧ ∀ j,
        τ ((poleOperator x t P (T j).site)^2) = σ ((poleOperator x t Q (T j).site)^2) ∧
        τ (testOperator x t P (T j))⁺ ≤ σ (testOperator x t Q (T j))⁺ := by
  let H j := testOperator x t P (T j)
  choose R hR eqR _ using fun j => positive_part_trace_maximum M.algebra M.trace M.cyclic (H j) (testOperator_sa _ _ _ hp _)
  let Y := Sum.elim P R
  have proj (i : I ⊕ ℕ) : IsStarProjection (Y i) := by cases i with | inl i => exact hp i | inr j => exact hR j
  obtain ⟨d, hd, Z, hZ, heq, htest⟩ := countable_observations h M Y proj x t T ht hm hz
  let ρ := matrixFinitePositiveTrace d hd (hyperfilter ℕ)
  let τ := realPartTrace M.trace.toLinearMap
  let σ := realPartTrace ρ.toLinearMap
  have hσ (a b) : σ (a*b) = σ (b*a) := congrArg Complex.re (matrixFiniteTrace_mul_comm d hd (hyperfilter ℕ) a b)
  have hτ (a b) : τ (a*b) = τ (b*a) := congrArg Complex.re (M.cyclic a b)
  refine ⟨d, hd, Z ∘ Sum.inl, (fun i => hZ _), fun i => ?_, fun j => ⟨?_, ?_⟩⟩
  · change τ (P i) = σ (Z (.inl i))
    have e : σ (Z (.inl i)*Z (.inl i)) = τ (P i*P i) := heq i
    simpa only [(hZ _).isIdempotentElem.eq, (hp _).isIdempotentElem.eq] using e.symm
  · exact (eval_square τ Y x t _).trans ((htest j).1.symm.trans (eval_square σ Z x t _).symm)
  · change τ (H j)⁺ ≤ σ (testOperator x t (Z ∘ Sum.inl) (T j))⁺
    rw [← eqR j]
    exact (le_of_eq (eval_tester τ hτ Y proj x t (T j) j)).trans ((htest j).2.trans
      ((le_of_eq (eval_tester σ hσ Z hZ x t (T j) j).symm).trans
        (projection_pairing_le_posPart ρ (matrixFiniteTrace_mul_comm d hd (hyperfilter ℕ)) _ _ (hZ _) (testOperator_sa _ _ _ (fun i => hZ _) _))))

end SynchronousBinary.Six
