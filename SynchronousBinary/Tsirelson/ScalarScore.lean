import SynchronousBinary.Tsirelson.ScalarLift

/-! ## The transfer of the three quadratic score arrays
Unnormalized traces are used throughout. If the trace of e is one,
multiply the trace by r to get the normalized trace at p. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

namespace Frame
variable (F : Frame c H η A)

def K (i j : I) := star (F.shift i) * F.D * F.shift j

lemma K_entry (i j : I) (u v : List I) : star (F.V u) * F.K i j * F.V v =
    F.G (i :: u) (j :: v) := by
  rw [G,← F.shift_V i u, ← F.shift_V j v, star_mul, K]
  simp only [mul_assoc]

lemma K_resolve (i j : I) : F.K i j =
    ∑ u : Lower c H, F.K i j * F.V u.val * star (F.V u.val) := by
  calc
    _ = star (F.shift i) * F.D * ∑ u : Lower c H, F.V (j :: u.val) * star (F.V u.val) := rfl
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [K, ← F.shift_V j u]
      simp only [mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
lemma trace_mass (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a)) :
    σ F.p = (Fintype.card (Lower c H) + η) * σ F.e := by
  have h := congrArg σ F.total
  rw [map_add, map_sum, map_sum] at h
  have top := congrArg σ F.trace_top
  rw [map_sum, map_smul, smul_eq_mul] at top
  have lo (u : Lower c H) : σ (F.V u.val * star (F.V u.val)) = σ F.e := by
    rw [cyc, F.copy _ u.property]
  simp only [lo, fun t : TopWord c H => cyc (F.V t.val) (star (F.V t.val)),top,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [add_mul]
  exact h.symm

lemma trace_K (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a)) (i j : I) :
    σ (F.K i j) = ∑ u : Lower c H, σ (F.G (i :: u.val) (j :: u.val)) := by
  conv_lhs => rw [F.K_resolve i j,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [cyc, ← mul_assoc,F.K_entry]

lemma pair_K (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a)) (i j k l : I) :
    σ (F.K i j * F.K k l) =
      ∑ u : Lower c H, ∑ v : Lower c H,
        σ (F.G (i :: u.val) (j :: v.val) * F.G (k :: v.val) (l :: u.val)) := by
  have expand : F.K k l = ∑ u : Lower c H, F.K k l * F.V u.val * star (F.V u.val) :=
    F.K_resolve k l
  have expand' : F.K i j = ∑ v : Lower c H, F.K i j * F.V v.val * star (F.V v.val) :=
    F.K_resolve i j
  conv_lhs => rw [expand, Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  conv_lhs => rw [expand', Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← F.K_entry i j u.val v.val, ← F.K_entry k l v.val u.val]
  conv_lhs => rw [← mul_assoc,cyc]
  simp only [mul_assoc]

theorem score_X (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hr : 0 < r) (i : I) :
    (r • σ) (X (F.W r) i) = r^2 *
      ∑ u : Lower c H, σ (F.G (i :: u.val) (i :: u.val)) := by
  change r * σ (blocks (F.W r) i i) = _
  rw [F.W_block hr, map_smul, smul_eq_mul, ← F.trace_K σ cyc, K]
  ring

theorem score_X2 (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hr : 0 < r) (i j : I) :
    (r • σ) (X (F.W r) i * X (F.W r) j) = r^3 *
      ∑ u : Lower c H, ∑ v : Lower c H,
        σ (F.G (i :: u.val) (i :: v.val) * F.G (j :: v.val) (j :: u.val)) := by
  change r * σ (blocks (F.W r) i i * blocks (F.W r) j j) = _
  rw [F.W_block hr, F.W_block hr, smul_mul_assoc, mul_smul_comm, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← F.pair_K σ cyc]
  unfold K
  ring

theorem score_Y2 (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hr : 0 < r) (i j : I) :
    (r • σ) (Y (F.W r) i * Y (F.W r) j) = r^3 *
      ∑ u : Lower c H, ∑ v : Lower c H,
        σ (F.G (i :: u.val) (j :: v.val) * F.G (j :: v.val) (i :: u.val)) := by
  change r * σ (Y (F.W r) i * Y (F.W r) j) = _
  rw [(trace_moments σ cyc (F.W r) i j).2.2, F.W_block hr, F.W_block hr,
    smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul, ← F.pair_K σ cyc]
  unfold K
  ring


variable [Fintype I]

theorem path_sum (σ : A →ₗ[ℝ] ℝ) (unit : σ F.e = 1) :
    (∑ i, c i * ∑ u : Lower c H, σ (F.G (i :: u.val) (i :: u.val))) =
      (∑ u : Lower c H, cost c u.val) + η * H := by
  let d := fun w => σ (F.G w w)
  have recD (u : Lower c H) : d u.val = 1 + ∑ i, d (i :: u.val) := by
    unfold d
    rw [F.G_rec u.val u.val,F.copy _ u.property,map_add,unit,map_sum]
  have top : (∑ t : TopWord c H, d t.val) = η := by
    unfold d
    simp only [F.G_top, ← map_sum,F.Q_trace, map_smul,smul_eq_mul,unit,mul_one]
  have eq := split_cons F.hc F.hH (fun w => cost c w * d w)
    (fun w hw => by simp only [d,F.G_past_left hw,map_zero,mul_zero])
  have aux : (∑ u : Lower c H, cost c u.val * d u.val) =
      (∑ u : Lower c H, cost c u.val) +
        ∑ i, ∑ u : Lower c H, cost c u.val * d (i :: u.val) := by
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [recD,mul_add,mul_one,Finset.mul_sum]
  have high : (∑ t : TopWord c H, cost c t.val * d t.val) = H * η := by
    simp only [fun t : TopWord c H => t.property, ← Finset.mul_sum, top]
  rw [aux,high,cost_nil,zero_mul,zero_add] at eq
  simp only [cost_cons,add_mul,Finset.sum_add_distrib, ← Finset.mul_sum] at eq
  change (∑ i, c i * ∑ u : Lower c H, d (i :: u.val)) = _
  linarith

/-- The projection constructed from any admissible frame attains the exact
lower bound. The trace σ/r⁻¹ is normalized at p. -/
theorem attains (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (unit : σ F.e = 1) (hr : 0 < r) :
    (∑ i, c i * (r • σ) (F.P r (some i) (some i))) =
      r^2 * ((∑ u : Lower c H, cost c u.val) + η * H) := by
  change (∑ i, c i * (r • σ) (X (F.W r) i)) = _
  rw [← F.path_sum σ unit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.score_X σ cyc hr]
  ring

end Frame
end SynchronousBinary.Tsirelson.ScalarTrace
