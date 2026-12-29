import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Sections 12–13. Solve the normal equations on a singular tangent space.
All choices give the same response. On a transversal obtain a uniform quadratic
remainder in the expansion at the squared summation map. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open scoped RealInnerProductSpace

section Hessian
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]
    {H : V →ₗ[ℝ] V} {L : V →ₗ[ℝ] Y} {W : Y →ₗ[ℝ] V}

/-- H W = Lᵀ. It is unnecessary to choose a distinguished pseudoinverse. -/
def Lifts (H : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] Y) (W : Y →ₗ[ℝ] V) : Prop :=
  ∀ y, H (W y) = L.adjoint y

theorem lift_exists (hH : H.IsSymmetric) (hker : H.ker ≤ L.ker) :
    ∃ W, Lifts H L W := by
  have hr : L.adjoint.range ≤ H.range := by
    have ht := Submodule.orthogonal_le hker
    rwa [L.orthogonal_ker, H.orthogonal_ker, hH.adjoint_eq] at ht
  obtain ⟨g, hg⟩ := H.rangeRestrict.exists_rightInverse_of_surjective H.range_rangeRestrict
  let J := L.adjoint.codRestrict H.range (fun y => hr ⟨y, rfl⟩)
  refine ⟨g.comp J, fun y => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (J y))

theorem response_unique (hker : H.ker ≤ L.ker) (h : Lifts H L W)
    {W' : Y →ₗ[ℝ] V} (h' : Lifts H L W') : L.comp W = L.comp W' := by
  ext y
  have hm : W y - W' y ∈ H.ker := by
    rw [LinearMap.mem_ker, map_sub, h, h', sub_self]
  simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.comp_apply] using hker hm

theorem response_symmetric (hH : H.IsSymmetric) (h : Lifts H L W) :
    (L.comp W).IsSymmetric := by
  intro x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← L.adjoint_inner_right,
    ← L.adjoint_inner_left (W y) x, ← h, ← h, hH]

theorem response_positive (hpos : ∀ v, 0 ≤ ⟪H v, v⟫) (h : Lifts H L W)
    (y : Y) : 0 ≤ ⟪y, (L.comp W) y⟫ := by
  rw [LinearMap.comp_apply, ← L.adjoint_inner_left, ← h]
  exact hpos _

/-- With e the constant vector, this gives Aε 1 = 0. -/
theorem response_kills_constant (hker : H.ker ≤ L.ker) (h : Lifts H L W)
    (e : Y) (hzero : ∀ v, ⟪e, L v⟫ = 0) : L (W e) = 0 := by
  apply hker
  rw [LinearMap.mem_ker, h]
  exact ext_inner_right ℝ fun v => by rw [L.adjoint_inner_left, hzero, inner_zero_left]

theorem response_centering (hker : H.ker ≤ L.ker) (h : Lifts H L W)
    (e : Y) (hzero : ∀ v, ⟪e, L v⟫ = 0) (a : ℝ) (y : Y) :
    ⟪y - a • e, L (W (y - a • e))⟫ = ⟪y, L (W y)⟫ := by
  rw [map_sub, map_smul, map_sub, map_smul, response_kills_constant hker h e hzero,
    smul_zero, sub_zero, inner_sub_left, real_inner_smul_left, hzero, mul_zero, sub_zero]

/-- Exact completion of the square on the full tangent space. -/
theorem response_square (hH : H.IsSymmetric) (h : Lifts H L W) (y : Y) (v : V) :
    2 * ⟪y, L v⟫ - ⟪H v, v⟫ = ⟪y, L (W y)⟫ - ⟪H (v - W y), v - W y⟫ := by
  have he : ⟪H v, W y⟫ = ⟪H (W y), v⟫ := (hH _ _).trans (real_inner_comm _ _)
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left, he, h,
    L.adjoint_inner_left, L.adjoint_inner_left]
  ring

theorem response_maximum (hH : H.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪H v, v⟫)
    (h : Lifts H L W) (y : Y) :
    IsGreatest (Set.range (fun v => 2 * ⟪y, L v⟫ - ⟪H v, v⟫)) ⟪y, L (W y)⟫ := by
  constructor
  · exact ⟨W y, by dsimp only; rw [response_square hH h, sub_self, map_zero, inner_zero_left, sub_zero]⟩
  · rintro r ⟨v, rfl⟩
    dsimp only
    rw [response_square hH h]
    exact sub_le_self _ (hpos _)

/-- Velocity cancellation in (12.7) from lower bounds for the two increments.
No operator norm of v occurs here. -/
theorem response_lower (h : Lifts H L W) (B : Y) (v : V) (smooth cusp c e f : ℝ)
    (hs : ⟪H (W B), v⟫ - ⟪H (W B), W B⟫ / 2 - e ≤ smooth)
    (hw : -⟪B, L v⟫ + c - f ≤ cusp) :
    -⟪B, L (W B)⟫ / 2 + c - (e+f) ≤ smooth + cusp := by
  rw [h, L.adjoint_inner_left, L.adjoint_inner_left] at hs
  linarith

theorem response_upper (h : Lifts H L W) (B : Y) (smooth cusp c e f : ℝ)
    (hs : smooth ≤ ⟪H (W B), W B⟫ / 2 + e)
    (hw : cusp ≤ -⟪B, L (W B)⟫ + c + f) :
    smooth + cusp ≤ -⟪B, L (W B)⟫ / 2 + c + (e+f) := by
  rw [h, L.adjoint_inner_left] at hs
  linarith

/-- Quantitative (13.3) on a transversal. Here H = Sᵀ S + ε T, S is the
summation map, v is the unperturbed lift of y, w is the maximizing velocity.
The error is nonnegative and at most ε² ‖T v‖²/c for either sign of ε. -/
theorem first_variation (S : V →ₗ[ℝ] Y) (T : V →ₗ[ℝ] V)
    (ε c : ℝ) (hc : 0 < c) (hH : H.IsSymmetric)
    (hcoerce : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hpert : ∀ z, H z = S.adjoint (S z) + ε • T z)
    (y : Y) (v w : V) (hv : S v = y) (hw : H w = S.adjoint y) :
    let err := ⟪y, S w⟫ - (‖y‖ ^ 2 - ε * ⟪T v, v⟫)
    0 ≤ err ∧ err ≤ ε ^ 2 * ‖T v‖ ^ 2 / c := by
  let u := w-v
  have hu : H u = -(ε • T v) := by
    rw [show u = w-v from rfl, map_sub, hw, hpert v, hv]
    abel
  have herr : ⟪y, S w⟫ - (‖y‖ ^ 2 - ε * ⟪T v, v⟫) = ⟪H u, u⟫ := by
    have hm : ⟪H v, w⟫ = ⟪H w, v⟫ := (hH _ _).trans (real_inner_comm _ _)
    unfold u
    rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left, hm, hw, hpert v,
      hv, inner_add_left, real_inner_smul_left, S.adjoint_inner_left,
      S.adjoint_inner_left, hv, real_inner_self_eq_norm_sq]
    ring
  dsimp only
  rw [herr]
  have h := hcoerce u
  constructor
  · exact le_trans (mul_nonneg hc.le (sq_nonneg _)) h
  · have hub : ⟪H u, u⟫ ≤ |ε| * ‖T v‖ * ‖u‖ := by
      simpa only [hu, norm_neg, norm_smul, Real.norm_eq_abs] using real_inner_le_norm (H u) u
    rw [le_div_iff₀ hc]
    have hk := sq_nonneg (|ε| * ‖T v‖ - c * ‖u‖)
    have he : (|ε| * ‖T v‖) ^ 2 = ε ^ 2 * ‖T v‖ ^ 2 := by rw [mul_pow, sq_abs]
    rw [sub_sq, he] at hk
    linarith [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_left hub hc.le]

end Hessian
end SynchronousBinary.Tsirelson.Response
