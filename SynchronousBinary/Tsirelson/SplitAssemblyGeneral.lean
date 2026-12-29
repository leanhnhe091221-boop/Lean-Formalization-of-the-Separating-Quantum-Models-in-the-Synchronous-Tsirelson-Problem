import SynchronousBinary.Tsirelson.SplitAssemblyRepair
import SynchronousBinary.Tsirelson.SplitErrorGram

/-! The general transfer in Lemma 5.2. For each row, subtract its
expansion in two independent rows. The resulting linear functional
annihilates the kernel. Its squared two-norm is thus controlled by the
original positive semidefinite score. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open Weighted (MQ utrace)
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

theorem Frame.row_estimate (h : Frame M s x y) (f : Axes x y) (k : ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (T : ι → MQ d),
      (∀ i, IsSelfAdjoint (T i)) →
      gram (utrace d hd) (f.a k • T f.i + f.b k • T f.j - T k) ≤
        K * score (utrace d hd) M (fun i => (s i:ℂ) • T i) := by
  classical
  let v := fun j => (if j = f.i then f.a k / s f.i else 0)
    + (if j = f.j then f.b k / s f.j else 0) - (if j = k then 1 / s k else 0)
  have hs (i) := (h.scales i).ne'
  have hv (g : ι → ℝ) (hg : M *ᵥ g = 0) : v ⬝ᵥ g = 0 := by
    obtain ⟨a,b,he⟩ := (h.kernel _).mp hg
    simp only [v,dotProduct,add_mul,sub_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,he,← mul_assoc,div_mul_cancel₀ _ (hs _)]
    rw [f.basisX k,f.basisY k]
    ring
  obtain ⟨K,hK,hg⟩ := gram_of_orthogonal h.positive v hv
  refine ⟨K,hK,?_⟩
  intro d hd T hT
  let Z := fun i => (s i:ℂ) • T i
  have hz (i) : IsSelfAdjoint (Z i) := by
    change star (Z i) = _
    simp [Z,star_smul,(hT i).star_eq]
  have he : (∑ j, (v j:ℂ) • Z j) = f.a k • T f.i + f.b k • T f.j - T k := by
    simp only [Z,Complex.coe_smul,v,add_smul,sub_smul,ite_smul,zero_smul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true]
    simp only [smul_smul,div_mul_cancel₀ _ (hs _),one_smul]
  rw [← he]
  exact hg d hd Z hz

theorem Frame.correction (h : Frame M s x y) : FrameCorrection M s x y := by
  obtain ⟨f⟩ := axes_exist h.lines h.unit
  obtain ⟨H,hH,hfix⟩ := f.repair
  choose K hK hrow using h.row_estimate f
  intro R
  let C := (‖K‖+1) * (|R|+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨H*C,mul_pos hH hC,?_⟩
  intro d hd T hT hT2 hT0 t _ hz
  have hb (k) : gram (utrace d hd) (f.a k • T f.i + f.b k • T f.j - T k) ≤ C*t^2 := by
    refine (hrow k d hd T hT).trans ((mul_le_mul_of_nonneg_left hz (hK k).le).trans ?_)
    rw [← mul_assoc]
    have hk : K k ≤ ‖K‖+1 := (le_abs_self _).trans
      ((show |K k| ≤ ‖K‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm K k).trans
        (le_add_of_nonneg_right zero_le_one))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self R).trans
      (le_add_of_nonneg_right zero_le_one)) (hK k).le).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  rw [mul_assoc H]
  exact hfix d hd T hT hT2 (hT0 f.i) (C*t^2) (by positivity) hb

/-- Lemma 5.2, full transfer for arbitrary positive scales and
any frame with three pairwise nonparallel projective directions. -/
theorem Frame.transfer [DecidableEq ι] (h : Frame M s x y)
    (hm : QuadraticTransfer M) : QuadraticTransfer (S M s x y) :=
  h.transfer_of_correction h.correction hm

end SynchronousBinary.Tsirelson.Split

namespace SynchronousBinary.Tsirelson
open Split Matrix

/-- Lemma 5.2 with the entire kernel statement and transfer implication. -/
theorem lemma_5_2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {s x y : ι → ℝ} (h : Frame M s x y) :
    (Split.D M x y).PosSemidef ∧
    (∀ f, Split.D M x y *ᵥ f = 0 ↔ ∃ a : ℝ, f = a • s) ∧
    R M x y *ᵥ s = 0 ∧
    (H M s x y).PosSemidef ∧ (S M s x y).PosSemidef ∧
    (QuadraticTransfer M → QuadraticTransfer (S M s x y)) :=
  ⟨D_psd h.positive x y,h.D_kernel,h.Rs,h.H_psd,h.S_psd,h.transfer⟩

end SynchronousBinary.Tsirelson
