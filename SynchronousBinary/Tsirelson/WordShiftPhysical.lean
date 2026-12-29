import SynchronousBinary.Tsirelson.WordShiftField
import SynchronousBinary.Tsirelson.ResponseMoment

/-! The Taylor coefficients in spectral coordinates. The generator
variation is the actual derivative from Lemma 7.2. The block model
allows a proper outer corner in the original coefficient algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Response
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {B : Type*} [CStarAlgebra B]

def direction (F : Frame B) (x : B) (i : Fin 4) :=
  bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)

theorem direction_smul (F : Frame B) (x : B) (t : ℝ) (i : Fin 4) :
    direction F (t • x) i = t • direction F x i := by
  have h : F.C 0 (t • x) = t • F.C 0 x := by
    simp only [Frame.C, Frame.adjoint, Frame.R_zero,map_zero,neg_zero,rotate_zero,
      twirl_zero,bracket,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,
      Finset.smul_sum,smul_comm t]
  rw [direction, direction, h,map_smul, smul_comm (1/2:ℝ), ← smul_add, bracket, bracket,
    smul_mul_assoc,mul_smul_comm,smul_sub]

def center (ρ : ℝ) (p : B) := p - ρ • (1:B)

theorem center_bound {p : B} (hp : IsStarProjection p) {ρ : ℝ} (hr : |ρ| ≤ 1) :
    ‖center ρ p‖ ≤ 2 := by
  have hn : ‖(1:B)‖ ≤ 1 := (show IsStarProjection (1:B) from .one B).norm_le
  have hb : ‖ρ • (1:B)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hr hn (norm_nonneg _) zero_le_one).trans (by norm_num)
  exact (norm_sub_le _ _).trans ((add_le_add hp.norm_le hb).trans (by norm_num))

theorem small_center {p : B} (hp : IsStarProjection p) {ρ : ℝ} (hr : |ρ| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖t • center ρ p‖ ≤ 2*t := by
  rw [norm_smul,Real.norm_of_nonneg ht,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (center_bound hp hr) ht

theorem section_taylor (F : Frame B) {t M H ρ : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ H)
    (hm : 4 * H ≤ M) {p : B} (hp : IsStarProjection p) (hr : |ρ| ≤ 1)
    (hs : ∀ i, ‖F.s i‖ ≤ M) (hd : ∀ i, ‖direction F (center ρ p) i‖ ≤ M)
    (S : Fin 4 → B)
    (ho : ∀ i, ‖S i - F.s i - direction F (t • center ρ p) i‖ ≤ H * ‖t • center ρ p‖^2)
    (i : Fin 4) : Taylor t M (F.s i) (direction F (center ρ p) i) (S i) := by
  refine ⟨hs i, hd i, ?_⟩
  rw [← direction_smul]
  calc
    _ ≤ H * ‖t • center ρ p‖^2 := ho i
    _ ≤ H * (2*t)^2 := by gcongr; exact small_center hp hr ht
    _ = 4 * H * t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)

variable {I A : Type*} [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Blocks (σ : B →ₗ[ℝ] ℝ) (τ : A →ₗ[ℝ] ℝ) (e : A) (I : Type*) [Fintype I]
    [DecidableEq I] where
  π : B →⋆ₙₐ[ℝ] Matrix (Option I) (Option I) A
  unit : π 1 = Matrix.diagonal (fun _ => e)
  norm : ∀ x i j, ‖π x i j‖ ≤ ‖x‖
  trace : ∀ x, ∑ i, τ (π x i i) = dimension I * σ x

variable {σ : B →ₗ[ℝ] ℝ} {τ : A →ₗ[ℝ] ℝ} {e : A}
  {a : Parameters} {F : Frame B} {M μ κ t ρ : ℝ}
  {c f : I → ℝ} {K : ShiftKernel (Option I)}

structure Spectral (L : Blocks σ τ e I) (F : Frame B) (a : Parameters)
    (M μ κ t ρ : ℝ) (c f : I → ℝ) (K : ShiftKernel (Option I)) : Prop where
  weights : F.w = a.w
  target : a.b = F.b - t*ρ
  coefficients : a.Bounded M
  scalar : |ρ| ≤ 1
  bounded : ∀ i, ‖F.s i‖ ≤ M
  velocity : ∀ p, IsStarProjection p → ∀ i, ‖direction F (center ρ p) i‖ ≤ M
  partialTrace : ∀ p, F.E (center ρ p) = 0 ↔ ∑ i, L.π p i i = κ • e
  eigen : L.π (a.eval F.s) = base e μ c + (t/2) • base e 0 f
  linear : ∀ p, F.E (center ρ p) = 0 →
    L.π (a.derivative F.s (direction F (center ρ p))) = (1/2:ℝ) • response K (L.π p)


def allowance (I : Type*) [Fintype I] (M t : ℝ) := dimension I ^ 2 * fieldCost M * t

omit [PartialOrder A] [StarOrderedRing A] in
theorem Blocks.pair (L : Blocks σ τ e I) (x y : B) :
    pairing τ (L.π x) (L.π y) = dimension I * σ (x*y) := by
  rw [← L.trace,map_mul]
  simp only [Matrix.mul_apply,map_sum,pairing]

omit [PartialOrder A] [StarOrderedRing A] in
theorem Blocks.mass (L : Blocks σ τ e I) (x : B) :
    errorMass (L.π x) ≤ dimension I ^ 2 * ‖x‖ := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => L.norm x i j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,dimension,sq,mul_assoc]
  exact le_rfl

variable {L : Blocks σ τ e I}

omit [PartialOrder A] [StarOrderedRing A] in
theorem Spectral.expansion (h : Spectral L F a M μ κ t ρ c f K)
    {H : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hh : 0 ≤ H) (hm : 4*H ≤ M)
    (p : B) (hp : IsStarProjection p) (hx : F.E (center ρ p) = 0)
    (S : Fin 4 → B)
    (ho : ∀ i, ‖S i - F.s i - direction F (t • center ρ p) i‖ ≤ H * ‖t • center ρ p‖^2) :
    Expansion τ e (L.π p) c t μ (allowance I M t) K f (σ (p * a.eval S)) := by
  refine ⟨L.π (a.eval S),L.pair _ _,?_⟩
  have hS := field_taylor h.coefficients ht hu
    (section_taylor F ht hh hm hp h.scalar h.bounded (h.velocity p hp) S ho)
  let R := a.eval S - a.eval F.s - t • a.derivative F.s (direction F (center ρ p))
  have he : L.π (a.eval S) - firstOrder e μ t c f K (L.π p) = L.π R := by
    rw [show L.π R = _ from map_sub L.π _ _,map_sub,map_smul,h.eigen,h.linear p hx]
    unfold firstOrder
    module
  rw [he]
  refine (L.mass R).trans ((mul_le_mul_of_nonneg_left hS.rem (sq_nonneg _)).trans ?_)
  exact le_of_eq (by unfold allowance; ring)

end SynchronousBinary.Tsirelson.Word.Shift
