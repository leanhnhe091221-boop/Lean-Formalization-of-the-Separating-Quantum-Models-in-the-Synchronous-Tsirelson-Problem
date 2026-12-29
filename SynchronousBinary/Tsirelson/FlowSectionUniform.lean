import SynchronousBinary.Tsirelson.FlowSectionProduct
import SynchronousBinary.Tsirelson.FlowSectionBounds

/-! Restriction of a product section to a family. A single neighborhood
and a single derivative bound work across every algebra in the family. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Family
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
  (D : Family A)

section Embedding
variable [DecidableEq ι]

theorem single_E (j : ι) {x : A j} (h : (D.F j).E x = 0) :
    D.product.E (lp.single ∞ j x) = 0 := by
  apply lp.ext
  funext k
  by_cases hk : k = j
  · subst k
    rw [product_E, lp.single_apply_self, h]
    rfl
  · rw [product_E, lp.single_apply_ne _ _ _ hk, map_zero]
    rfl

omit [∀ j, NormedAlgebra ℝ (A j)] [∀ j, NormOneClass (A j)] in
theorem single_star (j : ι) {x : A j} (h : star x = x) :
    star (lp.single ∞ j x) = lp.single ∞ j x := by
  apply lp.ext
  funext k
  change star (lp.single ∞ j x k) = lp.single ∞ j x k
  by_cases hk : k = j
  · subst k
    rw [lp.single_apply_self,h]
  · rw [lp.single_apply_ne _ _ _ hk, star_zero]

omit [∀ j, StarRing (A j)] [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)] in
theorem norm_single_le (j : ι) : ‖lp.singleContinuousLinearMap ℝ A ∞ j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, lp.singleContinuousLinearMap_apply, lp.norm_single (by simp : (0 : ENNReal) < ∞)]

omit [∀ j, StarRing (A j)] [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
    [DecidableEq ι] in
theorem norm_eval_le (j : ι) : ‖lp.evalCLM ℝ A ∞ j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero x j

end Embedding

variable [∀ j, CompleteSpace (A j)]

/-- The section obtained by varying only coordinate j. -/
def component [DecidableEq ι] (L : Fin 4 → lp A ∞ → lp A ∞) (j : ι) (i : Fin 4) :
    A j → A j := lp.evalCLM ℝ A ∞ j ∘ L i ∘ lp.singleContinuousLinearMap ℝ A ∞ j

theorem uniform_of_section [DecidableEq ι] (k : ℕ) (L : Fin 4 → lp A ∞ → lp A ∞)
    (h0 : ∀ i, L i 0 = D.product.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, D.product.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (D.product.T i x + (1/2:ℝ) • D.product.C 0 x)
        (D.product.s i))
    (he : ∀ᶠ x in 𝓝 (0:lp A ∞), D.product.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∑ i, D.product.w i • L i x = D.product.b • (1:lp A ∞) + x) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∀ j,
      let l := component L j
      (∀ i, l i 0 = (D.F j).s i) ∧
      (∀ i x, (D.F j).E x = 0 →
        fderiv ℝ (l i) 0 x = bracket ((D.F j).T i x + (1/2:ℝ) • (D.F j).C 0 x)
          ((D.F j).s i)) ∧
      ∀ x : A j, ‖x‖ < r →
        (∀ i, AnalyticAt ℝ (l i) x ∧ ∀ n : ℕ, n ≤ k → ‖iteratedFDeriv ℝ n (l i) x‖ ≤ K) ∧
        ((D.F j).E x = 0 → star x = x →
          (∀ i, star (l i x) = l i x ∧ l i x * l i x = 1) ∧
            ∑ i, (D.F j).w i • l i x = (D.F j).b • (1:A j) + x) := by
  classical
  obtain ⟨K,hK,hb⟩ := analytic_bounds L ha k
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (he.and hb)
  refine ⟨r,hr,K,hK,fun j => ?_⟩
  let S := lp.singleContinuousLinearMap ℝ A ∞ j
  let R := lp.evalCLM ℝ A ∞ j
  have rs (x : A j) : S x j = x := lp.single_apply_self _ _ _
  dsimp only [component]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply, map_zero, h0]
    rfl
  · intro i x hx
    have di : HasFDerivAt (L i) (fderiv ℝ (L i) 0) (S 0) := by
      rw [map_zero]
      exact (ha i).hasStrictFDerivAt.hasFDerivAt
    have d := R.hasFDerivAt.comp (0:A j) (di.comp (0:A j) S.hasFDerivAt)
    rw [d.fderiv]
    change (fderiv ℝ (L i) 0 (S x)) j = _
    rw [hd i (S x) (D.single_E j hx)]
    change bracket (D.product.T i (S x) j + (1/2:ℝ) • D.product.C 0 (S x) j)
        (D.product.s i j) = _
    rw [product_T, product_C_zero, product_s, rs]
  · intro x hx
    have hmem : S x ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (lp.norm_single (by simp : (0 : ENNReal) < ∞) j x).trans_lt hx
    obtain ⟨h1,h2⟩ := hu hmem
    refine ⟨fun i => ⟨(R.analyticAt _).comp ((h2 i).1.comp (S.analyticAt _)),
      fun n hn => (restriction_bound S R (norm_single_le j) (norm_eval_le j)
        (h2 i).1 n).trans ((h2 i).2 n hn)⟩, fun hE hs => ?_⟩
    obtain ⟨hy,hw⟩ := h1 (D.single_E j hE) (single_star j hs)
    refine ⟨fun i => ⟨congrArg R (hy i).1,congrArg R (hy i).2⟩,?_⟩
    have e := congrArg (fun y : lp A ∞ => y j) hw
    change (∑ i, D.product.w i • L i (S x)) j = D.product.b • (1 : A j) + S x j at e
    rw [sum_apply, product_w, product_b, rs, ← D.hw j, ← D.hb j] at e
    exact e

end SynchronousBinary.Tsirelson.Response.Flow.Family
