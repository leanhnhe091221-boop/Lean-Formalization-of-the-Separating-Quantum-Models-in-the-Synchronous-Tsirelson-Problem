import SynchronousBinary.Tsirelson.ScalarTraceFlag
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! ## Lower bound and energy commutation of Lemma 8.1 in the column coordinates
The input is the column after identifying its initial corner with 1-E and
making the zero-cost entry positive. All projections in the flag are constructed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I]

lemma zero_label (W : I → A) (o : A) (ho : 0 ≤ o)
    (r : ℝ) (sX : o * star o + (∑ i, X W i) = (1-r) • (1 : A))
    (L : A) (hL : IsSelfAdjoint L) (c : I → ℝ)
    (eqn : ∀ i, (c i • (1 : A) + L) * W i = W i * L) : Commute o L := by
  have hX : (∑ i, X W i) * L = L * (∑ i, X W i) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg star (eqn i)
    simp only [star_mul, star_add, star_smul, star_one, star_trivial, hL.star_eq] at h
    have he : (c i • (1 : A) + L) * X W i = X W i * (c i • (1 : A) + L) := by
      rw [X, ← mul_assoc, eqn, mul_assoc, ← h, mul_assoc]
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at he
    exact (add_left_cancel he).symm
  have hsq : Commute (o * o) L := by
    rw [ho.isSelfAdjoint.star_eq, ← eq_sub_iff_add_eq] at sX
    rw [commute_iff_eq, sX, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hX]
  have h := hsq.cfc_nnreal NNReal.sqrt
  rwa [← CFC.sqrt_eq_cfc, CFC.sqrt_mul_self o ho] at h

omit [PartialOrder A] [StarOrderedRing A] in
/-- Tracing the flow determines the mass of the empty word. -/
lemma initial_trace (τ : A →ₗ[ℝ] ℝ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (W : I → A) (E : A) (r : ℝ)
    (hf : (∑ i, (X W i - Y W i)) = E - r • (1 : A)) : τ E = r := by
  have h := congrArg τ hf
  simp only [map_sum, map_sub, map_smul, smul_eq_mul, one,
    fun i => (trace_moments τ cyc W i i).1, sub_self, Finset.sum_const_zero, mul_one] at h
  exact sub_eq_zero.mp h.symm

def withRoot {B : Type*} (o : B) (W : I → B) (u : Option I) : B := u.elim o W

set_option maxHeartbeats 1000000 in
/-- The scalar cost bound and commutator conclusion, starting just after
the polar identification of the initial corner. -/
theorem column_bound [DecidableEq I]
    (τ : A →ₗ[ℝ] ℝ) (one : τ 1 = 1) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (pos : ∀ x, 0 ≤ τ (star x * x)) (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (supports : TraceSupports τ)
    (W : I → A) (o E : A) (ho : 0 ≤ o) (e : IsStarProjection E)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (H η r : ℝ) (hH : 0 < H)
    [Fintype (Lower c H)] (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (sX : o * star o + (∑ i, X W i) = (1-r) • (1 : A))
    (sY : star o * o + (∑ i, Y W i) = 1-E) :
    let B := r^2 * ((∑ u : Lower c H, cost c u.val) + η * H)
    B ≤ (∑ i, c i * τ (X W i)) ∧
    ((∑ i, c i * τ (X W i)) = B →
      ∃ L : A, IsSelfAdjoint L ∧
      Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : A) + L))
        (blocks (withRoot o W))) := by
  intro B
  have hf := flow W o E r (by rw [ho.isSelfAdjoint.star_eq]) sX sY
  have ht := initial_trace τ one cyc W E r hf
  obtain ⟨P, hp, hs, hE, tr, tri⟩ := exists_flag τ supports E e W c hc H hH
  rw [ht] at tr
  let w := fun u : Lower c H => cost c u.val
  let d := levels w H
  obtain ⟨bound, iff_eq⟩ := word_bound τ one cyc pos faith W c E w H η r
    (fun u => u.property) hr rp hf P hp hs hE tr tri
  refine ⟨bound, fun eqn => ?_⟩
  have raised := (iff_eq.mp eqn).2
  let L := ∑ u, d u • P u
  have hL : IsSelfAdjoint L := by
    change star (∑ u, d u • P u) = _
    simp only [star_sum, star_smul, star_trivial, fun u => (hp u).isSelfAdjoint.star_eq]
    rfl
  have h : ∀ i, (c i • (1 : A) + L) * W i = W i * L :=
    fun i => intertwines P hs d (W i) (c i) (raised i)
  refine ⟨L, hL, commutes_blocks _ _ L hL ?_⟩
  rintro (_|i)
  · simpa only [withRoot, Option.elim_none, zero_smul, zero_add] using
      (zero_label W o ho r sX L hL c h).symm.eq
  · exact h i

end SynchronousBinary.Tsirelson.ScalarTrace
