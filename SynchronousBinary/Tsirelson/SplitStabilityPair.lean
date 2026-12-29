import SynchronousBinary.Tsirelson.SplitStability

/-! Two-axis correction for a general frame in Lemma 5.2. For two
symmetries U and X with target inner product c, the anticommutator defect
controls the square defect of X−cU as well as its diagonal part. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Weighted (MQ utrace)

namespace Stability
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    {τ : A →ₗ[ℝ] ℝ} {U X D P V : A} {c s : ℝ}

omit [StarRing A] [StarModule ℝ A] in
lemma pair_anti (hU : U*U=1) (X : A) (c : ℝ) :
    U*(X-c • U)+(X-c • U)*U = U*X+X*U - (2*c) • (1:A) := by
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hU]
  module

omit [StarRing A] [StarModule ℝ A] in
lemma pair_circle (hU : U*U=1) (hX : X*X=1) (hn : c^2+s^2=1) :
    (X-c • U)*(X-c • U) - s^2 • (1:A) =
      (-c) • (U*X+X*U - (2*c) • (1:A)) := by
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hU,hX,
    show s^2 = 1 - c^2 by linarith only [hn]]
  module

lemma pair_product (h : TraceLaws τ) (hu : IsSelfAdjoint U) (hU : U*U=1)
    (hx : IsSelfAdjoint X) (hX : X*X=1) (hc : c^2 ≤ 1) (Z : A) :
    err τ ((X-c • U)*Z) ≤ 4*err τ Z := by
  rw [sub_mul,smul_mul_assoc]
  apply (err_sub h _ _).trans
  rw [err_smul,err_symm_left τ hx hX,err_symm_left τ hu hU]
  linarith only [mul_le_of_le_one_left (h.pos Z) hc]

lemma pair_off_defect (h : TraceLaws τ) (hu : IsSelfAdjoint U) (hU : U*U=1)
    (hx : IsSelfAdjoint X) (hX : X*X=1) (hp : IsStarProjection P)
    (hPU : P-(1-P)=U) (hn : c^2+s^2=1) :
    err τ (star (off P (X-c • U))*off P (X-c • U) - s^2 • P) ≤
      4 * err τ (U*X+X*U - (2*c) • (1:A)) := by
  let D := X-c • U
  let F := U*X+X*U - (2*c) • (1:A)
  have hd : IsSelfAdjoint D := hx.sub ((IsSelfAdjoint.all c).smul hu)
  have hc : c^2 ≤ 1 := by linarith only [hn,sq_nonneg s]
  have hdiag : err τ (P*D*P) ≤ (1/2:ℝ)^2 * err τ F := by
    rw [← corner_diag hp hd]
    apply (err_corner h hp _).trans
    rw [diag_err hu hU hp hPU hd, pair_anti hU]
  have h₁ : err τ (P * (D*D - s^2 • (1:A)) * P) ≤ err τ F := by
    apply (err_corner h hp _).trans
    rw [pair_circle hU hX hn,err_smul,neg_sq]
    exact mul_le_of_le_one_left (h.pos F) hc
  have h₂ : err τ (P*D*(P*D*P)) ≤ err τ F := by
    rw [mul_assoc P D]
    apply (err_proj_left h hp _).trans
    apply (pair_product h hu hU hx hX hc _).trans
    linarith only [hdiag]
  rw [corner_defect hp hd]
  apply (err_sub h _ _).trans
  change _ ≤ 4 * err τ F
  linarith only [h₁,h₂]

omit [StarModule ℝ A] in
lemma scaled_supported (hp : IsStarProjection P) (D : A) (r : ℝ) :
    (1-P)*(r • off P D)*P = r • off P D := by
  simp only [off,mul_smul_comm,smul_mul_assoc]
  rw [← mul_assoc, ← mul_assoc, hp.one_sub.isIdempotentElem.eq,mul_assoc,
    hp.isIdempotentElem.eq]

lemma scaled_error (τ : A →ₗ[ℝ] ℝ) (W P : A) (hs : s ≠ 0) :
    err τ (star (s⁻¹ • W) * (s⁻¹ • W) - P) =
      (s⁻¹)^4 * err τ (star W*W - s^2 • P) := by
  have he : star (s⁻¹ • W) * (s⁻¹ • W) - P =
      (s⁻¹)^2 • (star W*W - s^2 • P) := by
    rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,← sq,
      smul_sub,smul_smul,← mul_pow,inv_mul_cancel₀ hs,one_pow,one_smul]
  rw [he,err_smul,← pow_mul]

lemma scaled_distance (h : TraceLaws τ) (hs : s ≠ 0) (hsq : s^2 ≤ 1) :
    err τ (s • (V+star V) - D) ≤
      8 * err τ (V - s⁻¹ • off P D) + 2 * err τ (blockDiag P D) := by
  let F := V - s⁻¹ • off P D
  have he : s • (V+star V) - D = s • (F + star F) - blockDiag P D := by
    simp only [F,blockDiag,star_sub,star_smul,star_trivial,smul_add,smul_sub,
      smul_smul,mul_inv_cancel₀ hs,one_smul]
    abel
  rw [he]
  apply (err_sub h _ _).trans
  rw [err_smul]
  have ha := err_add h F (star F)
  rw [err_star h] at ha
  change _ ≤ 8 * err τ F + _
  linarith only [mul_le_of_le_one_left (h.pos (F+star F)) hsq,ha]

theorem pair_axis (h : TraceLaws τ) (hu : IsSelfAdjoint U) (hU : U*U=1)
    (hx : IsSelfAdjoint X) (hX : X*X=1) (hc : Polar τ U)
    (hn : c^2+s^2=1) (hs : s ≠ 0) :
    ∃ B : A, IsSelfAdjoint B ∧ B*B=1 ∧ U*B = -(B*U) ∧
      err τ (c • U+s • B-X) ≤ (32 * (s⁻¹)^4+1) * err τ (U*X+X*U - (2*c) • (1:A)) := by
  let D := X-c • U
  let F := U*X+X*U - (2*c) • (1:A)
  have hd : IsSelfAdjoint D := hx.sub ((IsSelfAdjoint.all c).smul hu)
  have hsq : s^2 ≤ 1 := by linarith only [hn,sq_nonneg c]
  obtain ⟨P,hp,hPU⟩ := half_projection hu hU
  obtain ⟨V,hvp,hvq,hV,hb⟩ := hc P hp hPU _ (scaled_supported hp D s⁻¹)
  obtain ⟨hB,hB₂,hUV⟩ := pauli_relations hp hPU hvp hvq hV
  refine ⟨V+star V,hB,hB₂,hUV,?_⟩
  rw [show c • U + s • (V+star V) - X = s • (V+star V) - D by dsimp only [D]; abel]
  rw [scaled_error _ _ _ hs] at hb
  have hb' : err τ (V-s⁻¹ • off P D) ≤ (s⁻¹)^4 * (4 * err τ F) :=
    hb.trans (mul_le_mul_of_nonneg_left (pair_off_defect h hu hU hx hX hp hPU hn)
      (by positivity))
  apply (scaled_distance (P:=P) h hs hsq).trans
  rw [diag_err hu hU hp hPU hd, pair_anti hU]
  change 8 * err τ (V-s⁻¹ • off P D) + 2 * ((1/2:ℝ)^2 * err τ F) ≤
    (32 * (s⁻¹)^4+1) * err τ F
  linarith only [hb',h.pos F]

end Stability

/-- Uniform angular correction in an arbitrary matrix limit. Only the
first symmetry must be traceless. -/
theorem correct_pair (c s : ℝ) (hn : c^2+s^2=1) (hs : s ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (U X : MQ d),
      IsSelfAdjoint U → IsSelfAdjoint X → U*U=1 → X*X=1 → utrace d hd U = 0 →
      ∃ V : MQ d, IsSelfAdjoint V ∧ V*V=1 ∧ U*V = -(V*U) ∧
      gram (utrace d hd) (((c:ℂ) • U + (s:ℂ) • V) - X) ≤
        K*gram (utrace d hd) (U*X+X*U - ((2*c:ℝ):ℂ) • (1:MQ d)) := by
  refine ⟨32 * (s⁻¹)^4+1,by positivity,?_⟩
  intro d hd U X hu hx hU hX htr
  simp only [Complex.coe_smul]
  exact Stability.pair_axis (Stability.traceLaws_mq d hd) hu hU hx hX
    (Stability.polar_mq d hd htr) hn hs

end SynchronousBinary.Tsirelson.Split
