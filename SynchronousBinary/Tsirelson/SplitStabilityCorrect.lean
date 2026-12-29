import SynchronousBinary.Tsirelson.SplitStabilityCorner

/-! From the first relation to a genuine anticommuting pair. Only the
polar extension in equal-trace corners depends on the particular algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability
open SynchronousBinary.Tsirelson.Split.Cycle

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  {τ : A →ₗ[ℝ] ℝ} {P U V X Y : A}

def block (P D : A) := (2*z)⁻¹ • off P D

omit [StarRing A] [StarModule ℝ A] in
lemma block_mul (P D : A) : (2*z) • block P D = off P D := by
  rw [block,smul_smul,mul_inv_cancel₀ (mul_ne_zero (by norm_num) z_pos.ne'),one_smul]

omit [StarModule ℝ A] in
lemma block_supported (hp : IsStarProjection P) (D : A) :
    (1-P)*block P D*P = block P D := by
  simp only [block,off,mul_smul_comm,smul_mul_assoc]
  rw [← mul_assoc, ← mul_assoc, hp.one_sub.isIdempotentElem.eq,mul_assoc,
    hp.isIdempotentElem.eq]

lemma block_error (h : TraceLaws τ) (P D : A) :
    err τ (star (block P D)*block P D - P) ≤
      err τ (star (off P D)*off P D - (2*z)^2 • P) := by
  have he : (2*z)^2 • (star (block P D)*block P D - P) =
      star (off P D)*off P D - (2*z)^2 • P := by
    rw [smul_sub]
    conv_rhs =>
      lhs
      rw [← block_mul,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,← sq]
  rw [← he,err_smul]
  exact le_mul_of_one_le_left (h.pos _) (one_le_pow₀ scales.1)

lemma block_bound (h : TraceLaws τ) (hp : IsStarProjection P)
    (hu : IsSelfAdjoint U) (hU : U*U=1) (he : P-(1-P)=U)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hX : X*X=1) (hY : Y*Y=1) :
    err τ (star (block P (X-Y))*block P (X-Y) - P) ≤
      64 * err τ (X+Y+φ • U) := by
  let D := X-Y
  have hd : IsSelfAdjoint D := hx.sub hy
  have hb : err τ (blockDiag P D) ≤ 4 * err τ (X+Y+φ • U) := by
    rw [diag_err hu hU hp he hd]
    dsimp [D]
    linarith only [anti_error h hx hy hX hY U]
  have hbc : err τ (P*D*P) ≤ 4 * err τ (X+Y+φ • U) := by
    rw [← corner_diag hp hd]
    exact (err_corner h hp _).trans hb
  have h₁ : err τ (P * (D*D - (2*z)^2 • (1:A)) * P) ≤
      16 * err τ (X+Y+φ • U) :=
    (err_corner h hp _).trans (circle_error h hu hx hy hU hX hY)
  have h₂ : err τ (P * D * (P * D * P)) ≤ 16 * err τ (X+Y+φ • U) := by
    rw [mul_assoc P D]
    apply (err_proj_left h hp _).trans
    apply (err_diff_left h hx hy hX hY _).trans
    linarith only [hbc]
  apply (block_error h P D).trans
  rw [corner_defect hp hd]
  apply (err_sub h _ _).trans
  linarith only [h₁,h₂]

lemma pauli_distance (h : TraceLaws τ) {D : A} :
    err τ ((2*z) • (V+star V) - D) ≤
      32 * err τ (V-block P D) + 2 * err τ (blockDiag P D) := by
  let F := V-block P D
  have he : (2*z) • (V+star V) - D = (2*z) • (F + star F) - blockDiag P D := by
    have hs : (2*z) • star (block P D) = star (off P D) := by
      simpa only [star_smul,star_trivial] using congrArg star (block_mul P D)
    simp only [F,blockDiag,star_sub,smul_add,smul_sub,hs,block_mul]
    abel
  rw [he]
  apply (err_sub h _ _).trans
  rw [err_smul]
  have hb := err_add h F (star F)
  rw [err_star h] at hb
  have hs := mul_le_mul_of_nonneg_right scales.2 (h.pos (F+star F))
  change _ ≤ 32 * err τ F + _
  linarith only [hs,hb]

/-- The polar extension needed for the two spectral projections of U.
The matrix-limit realization is supplied by `polar_correct_mq`. -/
def Polar (τ : A →ₗ[ℝ] ℝ) (U : A) : Prop :=
  ∀ P : A, IsStarProjection P → P-(1-P)=U →
    ∀ W : A, (1-P)*W*P = W →
      ∃ V : A, star V*V=P ∧ V*star V=1-P ∧ (1-P)*V*P=V ∧
        err τ (V-W) ≤ err τ (star W*W-P)

theorem corrected_axis (h : TraceLaws τ) (hu : IsSelfAdjoint U) (hU : U*U=1)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hX : X*X=1) (hY : Y*Y=1)
    (hc : Polar τ U) :
    ∃ B : A, IsSelfAdjoint B ∧ B*B=1 ∧ U*B = -(B*U) ∧
      err τ ((2*z) • B - (X-Y)) ≤ 2056 * err τ (X+Y+φ • U) := by
  obtain ⟨P,hp,hPU⟩ := half_projection hu hU
  obtain ⟨V,hvp,hvq,hV,hb⟩ := hc P hp hPU (block P (X-Y)) (block_supported hp _)
  obtain ⟨hs,hsq,ha⟩ := pauli_relations hp hPU hvp hvq hV
  refine ⟨V+star V,hs,hsq,ha,?_⟩
  have h₁ := hb.trans (block_bound h hp hu hU hPU hx hy hX hY)
  apply (pauli_distance (P:=P) h).trans
  rw [diag_err hu hU hp hPU (hx.sub hy)]
  linarith only [h₁,anti_error h hx hy hX hY U]

end SynchronousBinary.Tsirelson.Split.Stability
