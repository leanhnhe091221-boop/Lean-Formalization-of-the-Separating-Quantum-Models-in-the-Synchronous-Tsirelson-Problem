import SynchronousBinary.Tsirelson.SplitAngular
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Section 5.1. Energy controls every linear combination of the
comparison tuple whose coefficient vector annihilates the kernel. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open Weighted (MQ utrace)
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ}

theorem range_of_orthogonal (hm : M.PosSemidef) (v : ι → ℝ)
    (hv : ∀ g, M *ᵥ g = 0 → v ⬝ᵥ g = 0) :
    ∃ w : ι → ℝ, M *ᵥ w = v := by
  classical
  have h : WithLp.toLp 2 v ∈ (LinearMap.ker M.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact hv u.ofLp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu))
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hm.isHermitian.eq] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩

/-- An explicit domination constant is 1 + wᵀMw when Mw = v. -/
theorem rank_one_domination (hm : M.PosSemidef) (v : ι → ℝ)
    (hv : ∀ g, M *ᵥ g = 0 → v ⬝ᵥ g = 0) :
    ∃ K : ℝ, 0 < K ∧ (K • M - vecMulVec v v).PosSemidef := by
  obtain ⟨w,hw⟩ := range_of_orthogonal hm v hv
  let K := w ⬝ᵥ v + 1
  have hwv : 0 ≤ w ⬝ᵥ v := by
    simpa only [star_trivial,hw] using hm.dotProduct_mulVec_nonneg w
  have hK : 0 < K := add_pos_of_nonneg_of_pos hwv zero_lt_one
  refine ⟨K,hK,PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_⟩
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_vecMulVec,
      star_trivial,star_trivial,hm.isHermitian.eq]
  intro g
  have he : vecMulVec v v *ᵥ g = (v ⬝ᵥ g) • v := by
    rw [vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  rw [star_trivial,sub_mulVec,smul_mulVec,he,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm g v]
  have sym := hm.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at sym
  have mix : w ⬝ᵥ M *ᵥ g = v ⬝ᵥ g := by
    simpa only [sym, hw, dotProduct_comm g v] using dotProduct_transpose_mulVec M w g
  have hh := hm.dotProduct_mulVec_nonneg (K • g - (v ⬝ᵥ g) • w)
  simp only [star_trivial,mulVec_sub,mulVec_smul,hw,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,mix,dotProduct_comm g v] at hh
  apply nonneg_of_mul_nonneg_right _ hK
  unfold K at hh ⊢
  linarith only [hh, sq_nonneg (v ⬝ᵥ g)]

theorem score_rank_one {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (v : ι → ℝ) {T : ι → A} (hT : ∀ i, IsSelfAdjoint (T i)) :
    score τ (vecMulVec v v) T = gram τ (∑ i, (v i:ℂ) • T i) := by
  simp only [gram,star_sum,star_smul,Complex.star_def,Complex.conj_ofReal,
    fun i => (hT i).star_eq, Finset.sum_mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
    map_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,score,bil,vecMulVec_apply,mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem gram_of_orthogonal (hm : M.PosSemidef) (v : ι → ℝ)
    (hv : ∀ g, M *ᵥ g = 0 → v ⬝ᵥ g = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (T : ι → MQ d),
      (∀ i, IsSelfAdjoint (T i)) →
      gram (utrace d hd) (∑ i, (v i:ℂ) • T i) ≤ K * score (utrace d hd) M T := by
  obtain ⟨K,hK,hm'⟩ := rank_one_domination hm v hv
  refine ⟨K,hK,?_⟩
  intro d hd T hT
  have h := score_pos (τ:=utrace d hd) hm'
    (matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ)) hT
  rw [score_sub_coeff,score_rank_one _ _ hT] at h
  convert sub_nonneg.mp h using 1
  simp only [score,bil,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,mul_assoc]

end SynchronousBinary.Tsirelson.Split
