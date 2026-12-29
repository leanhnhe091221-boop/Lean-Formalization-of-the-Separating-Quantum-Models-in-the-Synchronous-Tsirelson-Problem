import SynchronousBinary.Tsirelson.SplitAngular
import Mathlib.Tactic.Module

/-! Quantitative tracial estimates for the Pauli correction in §5.1.
All errors here are squared trace two-norms. The estimates require no
faithfulness, completeness or operator-norm structure. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
  {τ : A →ₗ[ℝ] ℝ}

def err (τ : A →ₗ[ℝ] ℝ) (X : A) := τ (star X * X)

structure TraceLaws (τ : A →ₗ[ℝ] ℝ) : Prop where
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  pos : ∀ a, 0 ≤ err τ a

lemma err_zero (τ : A →ₗ[ℝ] ℝ) : err τ 0 = 0 := by simp [err]

lemma err_star (h : TraceLaws τ) (X : A) : err τ (star X) = err τ X := by
  rw [err,err,star_star,h.cyclic X]

lemma err_add (h : TraceLaws τ) (X Y : A) :
    err τ (X+Y) ≤ 2 * (err τ X + err τ Y) := by
  have hp := h.pos (X-Y)
  simp only [err,star_add,star_sub,mul_sub,sub_mul,mul_add,add_mul,map_add,map_sub] at hp ⊢
  linarith only [hp]

lemma err_sub (h : TraceLaws τ) (X Y : A) :
    err τ (X-Y) ≤ 2 * (err τ X + err τ Y) := by
  have hp := h.pos (X+Y)
  simp only [err,star_add,star_sub,mul_sub,sub_mul,mul_add,add_mul,map_add,map_sub] at hp ⊢
  linarith only [hp]

lemma err_neg (τ : A →ₗ[ℝ] ℝ) (X : A) : err τ (-X) = err τ X := by simp [err]

lemma err_flip (τ : A →ₗ[ℝ] ℝ) (X Y : A) : err τ (X-Y) = err τ (Y-X) := by
  rw [← err_neg, neg_sub]

lemma err_smul [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ) (c : ℝ) (X : A) :
    err τ (c • X) = c^2 * err τ X := by
  simp only [err,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  ring

lemma err_symm_left (τ : A →ₗ[ℝ] ℝ) {S : A} (hs : IsSelfAdjoint S) (hu : S*S=1) (X : A) :
    err τ (S*X) = err τ X := by
  rw [err,err,star_mul,hs.star_eq,mul_assoc,← mul_assoc S S,hu,one_mul]

lemma err_symm_right (h : TraceLaws τ) {S : A} (hs : IsSelfAdjoint S) (hu : S*S=1) (X : A) :
    err τ (X*S) = err τ X := by
  rw [← err_star h,star_mul,hs.star_eq,err_symm_left τ hs hu,err_star h]

lemma err_proj_left (h : TraceLaws τ) {P : A} (hp : IsStarProjection P) (X : A) :
    err τ (P*X) ≤ err τ X := by
  have hn := h.pos ((1-P)*X)
  rw [err,star_mul,hp.one_sub.isSelfAdjoint.star_eq,mul_assoc,← mul_assoc (1-P) (1-P),
    hp.one_sub.isIdempotentElem.eq,sub_mul,one_mul,mul_sub,map_sub] at hn
  rw [err,star_mul,hp.isSelfAdjoint.star_eq,mul_assoc,← mul_assoc P P,
    hp.isIdempotentElem.eq,err]
  exact sub_nonneg.mp hn

lemma err_proj_right (h : TraceLaws τ) {P : A} (hp : IsStarProjection P) (X : A) :
    err τ (X*P) ≤ err τ X := by
  rw [← err_star h,star_mul,hp.isSelfAdjoint.star_eq]
  exact (err_proj_left h hp _).trans_eq (err_star h X)

lemma err_corner (h : TraceLaws τ) {P : A} (hp : IsStarProjection P) (X : A) :
    err τ (P*X*P) ≤ err τ X :=
  (err_proj_right h hp _).trans (err_proj_left h hp X)

lemma err_diff_left (h : TraceLaws τ) {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hX : X*X=1) (hY : Y*Y=1) (B : A) :
    err τ ((X-Y)*B) ≤ 4 * err τ B := by
  rw [sub_mul]
  have he := err_sub h (X*B) (Y*B)
  rw [err_symm_left τ hx hX,err_symm_left τ hy hY] at he
  linarith only [he]

lemma err_diff_right (h : TraceLaws τ) {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hX : X*X=1) (hY : Y*Y=1) (B : A) :
    err τ (B*(X-Y)) ≤ 4 * err τ B := by
  rw [← err_star h,star_mul,star_sub,hx.star_eq,hy.star_eq]
  exact (err_diff_left h hx hy hX hY _).trans_eq (by rw [err_star h])

end SynchronousBinary.Tsirelson.Split.Stability
