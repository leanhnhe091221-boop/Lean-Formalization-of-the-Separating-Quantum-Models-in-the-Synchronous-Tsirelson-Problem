import SynchronousBinary.Six.Clocks.SixCountableTests
import SynchronousBinary.Six.Pencils.SixPositivePartObstruction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Extension from a common countable dense collection of tangent tests to all
regular real parameters. Positive derivative coefficients are reduced using the
trace of the affine field, not by reversing a one-sided inequality. -/
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open Filter Set MatrixAnalysis TopologicalSpace
open scoped ComplexOrder CStarAlgebra Topology
variable {I V : Type*} [Fintype I] [CStarAlgebra V]

private abbrev Params (x : I → ℝ) := {r : ℝ // ∀ i, r ≠ x i} × ℝ × ℝ × ℝ

private def paramsTest (x : I → ℝ) (p : Params x) : TangentTest :=
  ⟨p.1.val, p.2.1, -p.2.2.1^2, p.2.2.2⟩

private theorem pole_continuous (x t : I → ℝ) (P : I → V) :
    Continuous (fun p : Params x => poleOperator x t P p.1.val) := by
  have nz (i : I) (p : Params x) : (p.1 : ℝ)-x i ≠ 0 := sub_ne_zero.mpr (p.1.property i)
  unfold poleOperator resCoeff
  fun_prop (disch := first | exact nz _ _ | exact nz _)

private theorem field_continuous (x t : I → ℝ) (P : I → V) (hp : ∀ i, IsStarProjection (P i)) :
    Continuous (fun p : Params x => (testOperator x t P (paramsTest x p))⁺) := by
  have ct : Continuous (fun p : Params x => testOperator x t P (paramsTest x p)) := by
    have nz (i : I) (p : Params x) : (p.1 : ℝ)-x i ≠ 0 := sub_ne_zero.mpr (p.1.property i)
    unfold testOperator paramsTest tangentCoeff resCoeff
    fun_prop (disch := first | exact nz _ _ | exact nz _)
  have pos (y : V) : y⁺ = cfc (fun r : ℝ => r⁺) y := by rw [CFC.posPart_def, cfcₙ_eq_cfc]
  simp only [pos]
  exact ct.cfc_of_mem_nhdsSet (fun r : ℝ => r⁺)
    (s := Set.univ) (by simp) (fun p => testOperator_sa _ _ _ hp _) (by fun_prop)

private def negTest (p : TangentTest) : TangentTest := ⟨p.site, -p.lam, -p.mu, -p.bias⟩

private theorem testOperator_neg (x t : I → ℝ) (P : I → V) (p : TangentTest) :
    testOperator x t P (negTest p) = -testOperator x t P p := by
  have h (i) : tangentCoeff p.site (-p.lam) (-p.mu) (x i) = -tangentCoeff p.site p.lam p.mu (x i) := by
    unfold tangentCoeff; ring
  simp only [testOperator, negTest, neg_smul, h, mul_neg, Finset.sum_neg_distrib, neg_add_rev, add_comm]

theorem FamilyComparison.all_tests {I : Type} [Fintype I] [Nonempty I]
    (h : FamilyComparison) (M : FiniteModel) (P : I → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t : I → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : I → MatrixFiniteOperatorAlgebra d hd (hyperfilter ℕ)),
      let τ := realPartTrace M.trace.toLinearMap
      let σ := realPartTrace (matrixFinitePositiveTrace d hd (hyperfilter ℕ)).toLinearMap
      (∀ i, IsStarProjection (Q i)) ∧ (∀ i, τ (P i) = σ (Q i)) ∧ ∀ T : TangentTest,
        (∀ i, T.site ≠ x i) → τ ((poleOperator x t P T.site)^2) = σ ((poleOperator x t Q T.site)^2) ∧
        τ (testOperator x t P T)⁺ ≤ σ (testOperator x t Q T)⁺ := by
  classical
  have ns : Nonempty (Params x) := by
    obtain ⟨r, hr⟩ := (Set.finite_range x).exists_notMem
    exact ⟨⟨⟨r, fun i hi => hr ⟨i, hi.symm⟩⟩,0,0,0⟩⟩
  let e := denseSeq (Params x)
  let tests := paramsTest x ∘ e
  obtain ⟨d, hd, Q, hQ, marg, data⟩ := h.countable_tests M P hp x t tests ht
    (fun j => neg_nonpos.mpr (sq_nonneg _)) (fun j => (e j).1.property)
  let τ := realPartTrace M.trace.toLinearMap
  let ν := matrixFinitePositiveTrace d hd (hyperfilter ℕ)
  let σ := realPartTrace ν.toLinearMap
  have ct : Continuous τ := Complex.continuous_re.comp (map_continuous M.trace)
  have cs : Continuous σ := Complex.continuous_re.comp (map_continuous ν)
  have allneg (p : Params x) : τ ((poleOperator x t P p.1.val)^2) = σ ((poleOperator x t Q p.1.val)^2) ∧
      τ (testOperator x t P (paramsTest x p))⁺ ≤ σ (testOperator x t Q (paramsTest x p))⁺ := by
    apply (denseRange_denseSeq (Params x)).induction_on (p := fun p => _ ∧ _) p _ data
    exact (isClosed_eq (ct.comp (pole_continuous x t P |>.pow 2)) (cs.comp (pole_continuous x t Q |>.pow 2))).inter
      (isClosed_le (ct.comp (field_continuous x t P hp)) (cs.comp (field_continuous x t Q hQ)))
  have testneg (T : TangentTest) (hz : ∀ i, T.site ≠ x i) (hmu : T.mu ≤ 0) :
      τ ((poleOperator x t P T.site)^2) = σ ((poleOperator x t Q T.site)^2) ∧
      τ (testOperator x t P T)⁺ ≤ σ (testOperator x t Q T)⁺ := by
    let p : Params x := ⟨⟨_,hz⟩,T.lam, Real.sqrt (-T.mu),T.bias⟩
    have he : paramsTest x p = T := by cases T; simp [paramsTest, p, Real.sq_sqrt (neg_nonneg.mpr hmu)]
    exact he ▸ allneg p
  refine ⟨d, hd, Q, hQ, marg, fun T hz => ?_⟩
  by_cases hmu : T.mu ≤ 0
  · exact testneg T hz hmu
  obtain ⟨sqeq, lower⟩ := testneg (negTest T) hz (neg_nonpos.mpr (le_of_not_ge hmu))
  refine ⟨sqeq, ?_⟩
  have unit : τ 1 = σ 1 := congrArg Complex.re (M.normalized.trans (matrixFiniteTrace_one d hd (hyperfilter ℕ)).symm)
  have marg' (i : I) : τ (P i) = σ (Q i) := marg i
  have mass : τ (testOperator x t P T) = σ (testOperator x t Q T) := by
    simp only [testOperator, map_add, map_smul, map_sum, unit, marg']
  rw [testOperator_neg, testOperator_neg, CFC.posPart_neg, CFC.posPart_neg] at lower
  have l1 := congrArg τ (CFC.posPart_sub_negPart (testOperator x t P T) (testOperator_sa _ _ _ hp _))
  have l2 := congrArg σ (CFC.posPart_sub_negPart (testOperator x t Q T) (testOperator_sa _ _ _ hQ _))
  simp only [map_sub] at l1 l2
  linarith only [mass, lower, l1, l2]

end SynchronousBinary.Six
