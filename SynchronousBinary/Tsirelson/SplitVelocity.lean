import SynchronousBinary.Tsirelson.SplitEliminate

/-! The trace-valued version of (5.4). No commutativity of the matrix
coefficients is required. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

theorem score_doubled (τ : A →ₗ[ℂ] ℂ) (M L : Matrix ι ι ℝ) (b c : ι → A) :
    score τ (doubled M L) (Sum.elim (b+c) (b-c)) = 4 * (score τ M b + score τ L c) := by
  simp only [doubled,score,bil,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Pi.add_apply,Pi.sub_apply,
    Matrix.add_apply,Matrix.sub_apply,sub_mul,add_mul,mul_add,mul_sub,map_add,map_sub,
    Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem cross_skew (ht : ∀ a b, τ (a*b) = τ (b*a)) (hm : M.PosSemidef)
    (x y : ι → ℝ) (c f : ι → A) :
    bil τ (R M x y) c f = -bil τ (R M x y) f c := by
  have hs := R_skew hm x y
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  rw [bil_swap ht,hs]
  simp [bil,Finset.sum_neg_distrib]

variable [DecidableEq ι]

def solve (M : Matrix ι ι ℝ) (s x y : ι → ℝ) := (regular M s x y)⁻¹ * R M x y

theorem Frame.solve_eq (h : Frame M s x y) : D M x y * solve M s x y = R M x y := by
  apply Matrix.mulVec_injective
  funext c
  rw [solve, ← mulVec_mulVec, ← mulVec_mulVec]
  exact h.normal_eq c

theorem Frame.square_operator (h : Frame M s x y) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (c f : ι → A) :
    score τ (D M x y) c + score τ (D M x y) f + 2 * bil τ (R M x y) f c =
    score τ (H M s x y) c + score τ (D M x y) (f + combine (solve M s x y) c) := by
  have hs : (solve M s x y)ᵀ * D M x y = -R M x y := by
    have he := congrArg Matrix.transpose h.solve_eq
    have hd := (D_psd h.positive x y).isHermitian.eq
    have hr := R_skew h.positive x y
    rw [conjTranspose_eq_transpose_of_trivial] at hd hr
    rwa [transpose_mul, hd,hr] at he
  have hH : H M s x y = D M x y + R M x y * solve M s x y := by
    rw [H,solve,Matrix.mul_assoc]
  rw [hH,score_add_coeff]
  unfold score
  rw [bil_add_left, bil_add_right, bil_add_right, bil_left, bil_left, hs, bil_right,
    h.solve_eq, bil_right, Matrix.neg_mul]
  have hneg (N : Matrix ι ι ℝ) (u v : ι → A) : bil τ (-N) u v = -bil τ N u v := by
    simp [bil, Finset.sum_neg_distrib]
  rw [hneg,hneg,cross_skew ht h.positive x y c f]
  ring

theorem Frame.minimum_operator (h : Frame M s x y) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (b c f g : ι → A) :
    score τ M b + score τ M g +
      (score τ (D M x y) c + score τ (D M x y) f + 2 * bil τ (R M x y) f c) =
      score τ (S M s x y) (Sum.elim (b+c) (b-c))/4 +
      score τ (D M x y) (f + combine (solve M s x y) c) + score τ M g := by
  rw [h.square_operator ht,S,score_doubled]
  ring

end SynchronousBinary.Tsirelson.Split
