import SynchronousBinary.Tsirelson.SplitStabilityTrace

/-! The symmetric and antisymmetric parts of the two adjacent
symmetries. Their squares add to four and they anticommute exactly.
Only the symmetric part needs to be replaced with its target value. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability
open SynchronousBinary.Tsirelson.Split.Cycle

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  {τ : A →ₗ[ℝ] ℝ} {U X Y : A}

lemma scales : 1 ≤ (2*z)^2 ∧ (2*z)^2 ≤ 4 := by
  rw [mul_pow,z_sq]
  constructor <;> linarith only [φ_large,φ_small]

lemma square_shift : 4 - φ^2 = (2*z)^2 := by
  rw [mul_pow,z_sq,φ_sq]
  ring

lemma anti_error (h : TraceLaws τ)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hX : X*X=1) (hY : Y*Y=1)
    (U : A) :
    err τ (U*(X-Y)+(X-Y)*U) ≤ 16 * err τ (X+Y+φ • U) := by
  let E := X+Y+φ • U
  let D := X-Y
  have eq : E*D+D*E = φ • (U*D+D*U) := by
    simp only [E,D,add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,hX,hY,smul_add]
    module
  have hb := err_add h (E*D) (D*E)
  rw [eq,err_smul] at hb
  have hu := mul_nonneg (show 0 ≤ φ^2-1 by linarith [φ_sq,φ_large])
    (h.pos (U*D+D*U))
  change err τ (U*D+D*U) ≤ 16*err τ E
  linarith only [hu,hb,show err τ (E*D) ≤ 4*err τ E from err_diff_right h hx hy hX hY E,
    show err τ (D*E) ≤ 4*err τ E from err_diff_left h hx hy hX hY E]

lemma circle_error (h : TraceLaws τ)
    (hu : IsSelfAdjoint U) (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hU : U*U=1) (hX : X*X=1) (hY : Y*Y=1) :
    err τ ((X-Y)*(X-Y) - ((2*z)^2) • (1:A)) ≤ 16 * err τ (X+Y+φ • U) := by
  let E := X+Y+φ • U
  have eq : (X-Y)*(X-Y) - ((2*z)^2) • (1:A) =
      φ • (U*E) - (E*X+E*Y) := by
    simp only [E,← square_shift,add_mul,mul_add,mul_sub,sub_mul,
      smul_mul_assoc,mul_smul_comm,hX,hY,hU]
    module
  rw [eq]
  have hb := err_sub h (φ • (U*E)) (E*X+E*Y)
  rw [err_smul,err_symm_left τ hu hU] at hb
  have hc := err_add h (E*X) (E*Y)
  rw [err_symm_right h hx hX,err_symm_right h hy hY] at hc
  have hm := mul_nonneg (show 0 ≤ 4 - φ^2 by linarith [φ_sq,φ_small]) (h.pos E)
  change _ ≤ 16 * err τ E
  linarith only [hb,hc,hm]

end SynchronousBinary.Tsirelson.Split.Stability
