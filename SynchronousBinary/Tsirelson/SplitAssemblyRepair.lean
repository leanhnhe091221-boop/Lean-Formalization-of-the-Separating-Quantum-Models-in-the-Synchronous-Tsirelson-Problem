import SynchronousBinary.Tsirelson.SplitAssemblyAxes
import SynchronousBinary.Tsirelson.SplitStabilityPair

/-! Quantitative recovery of two exact axes from the three rows.
The coefficients of the third line in the basis of the first two
are nonzero, so squaring the row relation controls the anticommutator. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Stability
open Weighted (MQ utrace)
set_option maxHeartbeats 1200000

variable {ι : Type} {x y : ι → ℝ}

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    {U X Y : A} {τ : A →ₗ[ℝ] ℝ}

theorem mixed_square_error (h : TraceLaws τ)
    (hu : IsSelfAdjoint U) (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hu2 : U*U=1) (hx2 : X*X=1) (hy2 : Y*Y=1)
    (a b c : ℝ) (hc : a^2+b^2+2*a*b*c=1) :
    (a*b)^2 * err τ (U*X+X*U-(2*c) • (1:A)) ≤
      2*(1+2*(a^2+b^2)) * err τ (a • U + b • X - Y) := by
  let Z := a • U + b • X
  let E := Z-Y
  have hleft : err τ (Z*E) ≤ 2*(a^2+b^2) * err τ E := by
    simp only [Z,add_mul,smul_mul_assoc]
    have he := err_add h (a • (U*E)) (b • (X*E))
    rw [err_smul,err_smul,err_symm_left τ hu hu2,err_symm_left τ hx hx2] at he
    linarith only [he]
  have heq : E*Y + Z*E = (a*b) • (U*X+X*U-(2*c) • (1:A)) := by
    have hs : a^2+b^2 = 1 - 2*a*b*c := by linarith
    rw [show E = Z-Y by rfl,sub_mul,mul_sub,hy2]
    rw [show Z*Z = _ from direction_square hu2 hx2 a b,hs]
    module
  have hsum := err_add h (E*Y) (Z*E)
  rw [heq,err_smul,err_symm_right h hy hy2] at hsum
  change _ ≤ _ * err τ E
  linarith only [hleft,hsum]

theorem propagation (h : TraceLaws τ) (a b c e : ℝ) (U V X Y : A) :
    err τ (a • U + b • (c • U + e • V) - Y) ≤
      2 * (b^2 * err τ (c • U + e • V - X) + err τ (a • U + b • X - Y)) := by
  rw [show a • U + b • (c • U + e • V) - Y =
      b • (c • U + e • V - X) + (a • U + b • X - Y) by module]
  rw [← err_smul]
  exact err_add h _ _

end

theorem Axes.repair [Fintype ι] (f : Axes x y) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (T : ι → MQ d),
      (∀ i, IsSelfAdjoint (T i)) → (∀ i, T i * T i = 1) → utrace d hd (T f.i) = 0 →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ k, gram (utrace d hd) (f.a k • T f.i + f.b k • T f.j - T k) ≤ δ) →
      ∃ W Z : MQ d, IsSelfAdjoint W ∧ IsSelfAdjoint Z ∧ W*W=1 ∧ Z*Z=1 ∧ W*Z = -(Z*W) ∧
        ∀ k, gram (utrace d hd) (((x k:ℂ) • W + (y k:ℂ) • Z) - T k) ≤ K*δ := by
  obtain ⟨H,hH,hcorr⟩ := correct_pair f.c f.e f.axis f.transverse
  let a := f.a f.l
  let b := f.b f.l
  let C := 2*(1+2*(a^2+b^2)) / (a*b)^2
  have hp : 0 < (a*b)^2 := sq_pos_of_ne_zero f.mixed
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2 * (‖f.b‖^2 * (H*C) + 1),by positivity,?_⟩
  intro d hd T ht ht2 htr δ hδ hb
  let τ := realTrace d hd
  have hτ := traceLaws_mq d hd
  let U := T f.i
  let X := T f.j
  let F := U*X+X*U - (2*f.c) • (1:MQ d)
  have hanti : err τ F ≤ C*δ := by
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact (mixed_square_error hτ (ht f.i) (ht f.j) (ht f.l) (ht2 f.i) (ht2 f.j)
      (ht2 f.l) a b f.c f.circle).trans (mul_le_mul_of_nonneg_left (hb f.l) (by positivity))
  obtain ⟨V,hv,hv2,ha,hv'⟩ := hcorr d hd U X (ht f.i) (ht f.j) (ht2 f.i) (ht2 f.j) htr
  simp only [Complex.coe_smul] at hv'
  have herr : err τ (f.c • U + f.e • V - X) ≤ H*C*δ := by
    rw [mul_assoc]
    exact hv'.trans (mul_le_mul_of_nonneg_left hanti hH.le)
  obtain ⟨W,Z,hw,hz,hw2,hz2,hwz,he⟩ := f.restore (ht f.i) hv (ht2 f.i) hv2 ha
  refine ⟨W,Z,hw,hz,hw2,hz2,hwz,?_⟩
  intro k
  rw [Complex.coe_smul,Complex.coe_smul,he]
  have hbk : f.b k ^ 2 ≤ ‖f.b‖^2 := by
    rw [← sq_abs (f.b k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm f.b k) _
  refine (propagation hτ (f.a k) (f.b k) f.c f.e U V X (T k)).trans ?_
  rw [mul_assoc 2,add_mul,one_mul,mul_assoc (‖f.b‖^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hbk herr (hτ.pos _) (sq_nonneg _)) (hb k)) (by norm_num)

end SynchronousBinary.Tsirelson.Split
