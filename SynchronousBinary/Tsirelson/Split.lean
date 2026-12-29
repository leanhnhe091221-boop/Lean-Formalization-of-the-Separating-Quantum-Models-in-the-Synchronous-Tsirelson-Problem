import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral splitting, §5.1

The real coefficient matrices in (5.3), their kernels and signs, and the
minimization in (5.4). The transfer of spectral laws requires a separate
analytic argument.
-/

noncomputable section
open Matrix
namespace SynchronousBinary.Tsirelson.Split

variable {ι : Type*}

/-- Non-parallel representatives of three projective directions. -/
def ThreeLines (x y : ι → ℝ) : Prop :=
  ∃ i j k, x i * y j - y i * x j ≠ 0 ∧ x j * y k - y j * x k ≠ 0 ∧ x k * y i - y k * x i ≠ 0

/-- Homogeneous quadratic interpolation on the three lines.
Also useful when recovering the three coefficients of a squared Pauli expansion. -/
theorem quadratic_vanishes {x y : ι → ℝ} (hl : ThreeLines x y) (a b c : ℝ)
    (hq : ∀ i, a * x i ^ 2 + b * x i * y i + c * y i ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨i,j,k,hij,hjk,hki⟩ := hl
  have hall (u v : ℝ) : a * u ^ 2 + b * u * v + c * v ^ 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (mul_ne_zero hij hjk) hki)
    linear_combination
      (u * y j - v * x j) * (x k * v - y k * u) * (x j * y k - y j * x k) * hq i +
      (u * y k - v * x k) * (x i * v - y i * u) * (x k * y i - y k * x i) * hq j +
      (u * y i - v * x i) * (x j * v - y j * u) * (x i * y j - y i * x j) * hq k
  have ha : a = 0 := by simpa using hall 1 0
  have hc : c = 0 := by simpa using hall 0 1
  exact ⟨ha, by simpa [ha,hc] using hall 1 1, hc⟩

variable [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

/-- The two columns are `s*x` and `s*y`, with pointwise multiplication. -/
structure Frame (M : Matrix ι ι ℝ) (s x y : ι → ℝ) : Prop where
  positive : M.PosSemidef
  scales : ∀ i, 0 < s i
  unit : ∀ i, x i ^ 2 + y i ^ 2 = 1
  lines : ThreeLines x y
  kernel : ∀ g, M *ᵥ g = 0 ↔ ∃ a b : ℝ, ∀ i, g i = s i * (a * x i + b * y i)

def D (M : Matrix ι ι ℝ) (x y : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => M i j * (x i * x j + y i * y j)

def R (M : Matrix ι ι ℝ) (x y : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => M i j * (x i * y j - y i * x j)

def regular (M : Matrix ι ι ℝ) (s x y : ι → ℝ) := D M x y + vecMulVec s s

def H [DecidableEq ι] (M : Matrix ι ι ℝ) (s x y : ι → ℝ) :=
  D M x y + R M x y * (regular M s x y)⁻¹ * R M x y

def doubled (M L : Matrix ι ι ℝ) := fromBlocks (M+L) (M-L) (M-L) (M+L)

def S [DecidableEq ι] (M : Matrix ι ι ℝ) (s x y : ι → ℝ) :=
  doubled M (H M s x y)

omit [Fintype ι] in
private theorem symmetry (hm : M.PosSemidef) (i j : ι) : M j i = M i j := by
  simpa using congrArg (fun N : Matrix ι ι ℝ => N i j) hm.isHermitian.eq

omit [Fintype ι] in
theorem R_skew (hm : M.PosSemidef) (x y : ι → ℝ) : (R M x y)ᴴ = -R M x y := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, Matrix.neg_apply, R, of_apply, symmetry hm i j]
  ring

theorem D_pair (M : Matrix ι ι ℝ) (x y f g : ι → ℝ) :
    f ⬝ᵥ D M x y *ᵥ g =
      (x * f) ⬝ᵥ M *ᵥ (x * g) + (y * f) ⬝ᵥ M *ᵥ (y * g) := by
  simp only [dot_mulVec_eq_sum_sum, D, of_apply, Pi.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem R_pair (M : Matrix ι ι ℝ) (x y f g : ι → ℝ) :
    f ⬝ᵥ R M x y *ᵥ g =
      (x * f) ⬝ᵥ M *ᵥ (y * g) - (y * f) ⬝ᵥ M *ᵥ (x * g) := by
  simp only [dot_mulVec_eq_sum_sum, R, of_apply, Pi.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem pos (hm : M.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  simpa only [star_trivial] using hm.dotProduct_mulVec_nonneg v

private theorem zero_iff (hm : M.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ M *ᵥ v = 0 ↔ M *ᵥ v = 0 := by
  simpa only [star_trivial] using hm.dotProduct_mulVec_zero_iff v

theorem D_psd (hm : M.PosSemidef) (x y : ι → ℝ) : (D M x y).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, star_trivial, D, of_apply, symmetry hm i j]
    ring
  intro f
  rw [star_trivial, D_pair]
  exact add_nonneg (pos hm _) (pos hm _)

theorem D_kernel_iff (hm : M.PosSemidef) (x y f : ι → ℝ) :
    D M x y *ᵥ f = 0 ↔ M *ᵥ (x * f) = 0 ∧ M *ᵥ (y * f) = 0 := by
  rw [← zero_iff (D_psd hm x y), D_pair, ← zero_iff hm, ← zero_iff hm]
  exact add_eq_zero_iff_of_nonneg (pos hm _) (pos hm _)

theorem Frame.columns (h : Frame M s x y) : M *ᵥ (x * s) = 0 ∧ M *ᵥ (y * s) = 0 := by
  constructor
  · exact (h.kernel _).2 ⟨1,0,by intro i; simp [mul_comm]⟩
  · exact (h.kernel _).2 ⟨0,1,by intro i; simp [mul_comm]⟩

theorem Frame.Ds (h : Frame M s x y) : D M x y *ᵥ s = 0 :=
  (D_kernel_iff h.positive x y s).2 h.columns

theorem Frame.Rs (h : Frame M s x y) : R M x y *ᵥ s = 0 := by
  apply dotProduct_eq_zero
  intro w
  rw [dotProduct_comm, R_pair, h.columns.1, h.columns.2, dotProduct_zero, dotProduct_zero, sub_zero]

theorem Frame.D_kernel (h : Frame M s x y) (f : ι → ℝ) :
    D M x y *ᵥ f = 0 ↔ ∃ a : ℝ, f = a • s := by
  constructor
  · intro hf
    obtain ⟨hx,hy⟩ := (D_kernel_iff h.positive x y f).1 hf
    obtain ⟨a,b,h₁⟩ := (h.kernel _).1 hx
    obtain ⟨c,d,h₂⟩ := (h.kernel _).1 hy
    simp only [Pi.mul_apply] at h₁ h₂
    have hq (i : ι) : c * x i ^ 2 + (d-a) * x i * y i + (-b) * y i ^ 2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (h.scales i).ne'
      linear_combination y i * h₁ i - x i * h₂ i
    obtain ⟨rfl,hda,hb⟩ := quadratic_vanishes h.lines c (d-a) (-b) hq
    have hba := neg_eq_zero.mp hb
    subst b
    have hda' := sub_eq_zero.mp hda
    subst d
    refine ⟨a, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination x i * h₁ i + y i * h₂ i - (f i - a * s i) * h.unit i
  · rintro ⟨a,rfl⟩
    rw [mulVec_smul, h.Ds, smul_zero]

private theorem rankOne_apply (s f : ι → ℝ) :
    vecMulVec s s *ᵥ f = (s ⬝ᵥ f) • s := by
  rw [vecMulVec_mulVec]
  funext i
  change s i * (s ⬝ᵥ f) = (s ⬝ᵥ f) * s i
  exact mul_comm _ _

theorem Frame.regular_pd (h : Frame M s x y) : (regular M s x y).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · exact (D_psd h.positive x y).isHermitian.add
      (show (vecMulVec s s).IsHermitian by rw [IsHermitian, conjTranspose_vecMulVec, star_trivial])
  intro f hf
  rw [star_trivial, regular, add_mulVec, dotProduct_add, rankOne_apply, dotProduct_smul,
      smul_eq_mul, dotProduct_comm f s]
  have hd := D_psd h.positive x y
  refine lt_of_le_of_ne (add_nonneg (pos hd f) (mul_self_nonneg _)) ?_
  intro hzero
  obtain ⟨hu,hv⟩ := (add_eq_zero_iff_of_nonneg (pos hd f) (mul_self_nonneg _)).1 hzero.symm
  obtain ⟨a,ha⟩ := (h.D_kernel f).1 ((zero_iff hd _).1 hu)
  have hsf := mul_self_eq_zero.mp hv
  apply hf
  apply dotProduct_self_eq_zero.mp
  calc
    f ⬝ᵥ f = (a • s) ⬝ᵥ f := by rw [← ha]
    _ = 0 := by rw [smul_dotProduct, hsf, smul_zero]

private theorem swap (hm : M.PosSemidef) (v w : ι → ℝ) :
    v ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ v := by
  have sym := hm.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at sym
  simpa only [sym] using dotProduct_transpose_mulVec M v w

theorem R_swap (hm : M.PosSemidef) (x y v w : ι → ℝ) :
    v ⬝ᵥ R M x y *ᵥ w = -(w ⬝ᵥ R M x y *ᵥ v) := by
  rw [R_pair,R_pair,swap hm (x*v),swap hm (y*v)]
  ring

/-- Rotation from moving Pauli axes to fixed axes, at the level of real coordinates. -/
theorem rotate (hm : M.PosSemidef) (x y c f : ι → ℝ) :
    (x*c - y*f) ⬝ᵥ M *ᵥ (x*c - y*f) + (y*c + x*f) ⬝ᵥ M *ᵥ (y*c + x*f) =
    c ⬝ᵥ D M x y *ᵥ c + f ⬝ᵥ D M x y *ᵥ f + 2 * (f ⬝ᵥ R M x y *ᵥ c) := by
  simp only [D_pair,R_pair, mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub]
  rw [swap hm (x*c) (y*f), swap hm (y*c) (x*f)]
  ring

variable [DecidableEq ι]

/-- Minus the minimizing off-diagonal velocity. -/
def offset (M : Matrix ι ι ℝ) (s x y c : ι → ℝ) :=
  (regular M s x y)⁻¹ *ᵥ R M x y *ᵥ c

theorem Frame.normal_eq (h : Frame M s x y) (c : ι → ℝ) :
    D M x y *ᵥ offset M s x y c = R M x y *ᵥ c := by
  let z := offset M s x y c
  have hz : regular M s x y *ᵥ z = R M x y *ᵥ c := by
    unfold z offset
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.regular_pd.isUnit),
      one_mulVec]
  rw [regular, add_mulVec, rankOne_apply] at hz
  have hzero := congrArg (fun v => s ⬝ᵥ v) hz
  rw [dotProduct_add, swap (D_psd h.positive x y) s z, h.Ds, dotProduct_zero, zero_add,
    dotProduct_smul, smul_eq_mul, R_swap h.positive, h.Rs, dotProduct_zero, neg_zero] at hzero
  have hs : s ⬝ᵥ z = 0 := by
    rcases mul_eq_zero.mp hzero with hs | hs
    · exact hs
    · rw [dotProduct_self_eq_zero.mp hs, zero_dotProduct]
  rw [hs,zero_smul,add_zero] at hz
  exact hz

/-- Completing the square gives the exact residual, including the null direction. -/
theorem Frame.square (h : Frame M s x y) (c f : ι → ℝ) :
    c ⬝ᵥ D M x y *ᵥ c + f ⬝ᵥ D M x y *ᵥ f + 2 * (f ⬝ᵥ R M x y *ᵥ c) =
    c ⬝ᵥ H M s x y *ᵥ c +
      (f + offset M s x y c) ⬝ᵥ D M x y *ᵥ (f + offset M s x y c) := by
  have hH : H M s x y *ᵥ c = D M x y *ᵥ c + R M x y *ᵥ offset M s x y c := by
    rw [H,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,offset]
  rw [hH,dotProduct_add,R_swap h.positive x y c (offset M s x y c), mulVec_add,add_dotProduct,
    dotProduct_add,dotProduct_add, swap (D_psd h.positive x y) (offset M s x y c) f, h.normal_eq]
  ring

theorem Frame.H_psd (h : Frame M s x y) : (H M s x y).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [H,IsHermitian,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,
      (D_psd h.positive x y).isHermitian.eq, R_skew h.positive,
      h.regular_pd.isHermitian.inv.eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  intro c
  let f := -offset M s x y c
  have he := rotate h.positive x y c f
  rw [h.square, show f + offset M s x y c = 0 from neg_add_cancel _, zero_dotProduct, add_zero] at he
  rw [star_trivial, ← he]
  exact add_nonneg (pos h.positive _) (pos h.positive _)

omit [DecidableEq ι] in
theorem doubled_score (M L : Matrix ι ι ℝ) (p q : ι → ℝ) :
    (Sum.elim p q) ⬝ᵥ doubled M L *ᵥ (Sum.elim p q) =
      (p+q) ⬝ᵥ M *ᵥ (p+q) + (p-q) ⬝ᵥ L *ᵥ (p-q) := by
  have block (u v : ι → ℝ) :
      Sum.elim p q ⬝ᵥ Sum.elim u v = p ⬝ᵥ u + q ⬝ᵥ v := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [doubled,fromBlocks_mulVec,block]
  change p ⬝ᵥ ((M+L) *ᵥ p + (M-L) *ᵥ q) + q ⬝ᵥ ((M-L) *ᵥ p + (M+L) *ᵥ q) = _
  simp only [add_mulVec,sub_mulVec,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub]
  ring

omit [DecidableEq ι] in
theorem doubled_psd {L : Matrix ι ι ℝ} (hm : M.PosSemidef) (hl : L.PosSemidef) :
    (doubled M L).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.fromBlocks (hm.isHermitian.add hl.isHermitian)
      (hm.isHermitian.sub hl.isHermitian).eq (hm.isHermitian.add hl.isHermitian)
  intro z
  rw [star_trivial, ← Sum.elim_comp_inl_inr z, doubled_score]
  exact add_nonneg (pos hm _) (pos hl _)

theorem Frame.S_psd (h : Frame M s x y) : (S M s x y).PosSemidef :=
  doubled_psd h.positive h.H_psd

/-- Identity (5.4) with the discarded nonnegative terms kept explicitly. -/
theorem Frame.minimum_score (h : Frame M s x y) (b c f g : ι → ℝ) :
    b ⬝ᵥ M *ᵥ b + g ⬝ᵥ M *ᵥ g +
      (x*c - y*f) ⬝ᵥ M *ᵥ (x*c - y*f) + (y*c + x*f) ⬝ᵥ M *ᵥ (y*c + x*f) =
    (Sum.elim (b+c) (b-c) ⬝ᵥ S M s x y *ᵥ Sum.elim (b+c) (b-c)) / 4 +
      (f + offset M s x y c) ⬝ᵥ D M x y *ᵥ (f + offset M s x y c) + g ⬝ᵥ M *ᵥ g := by
  have hp : b + c + (b - c) = b + b := by abel
  have hn : b + c - (b - c) = c + c := by abel
  rw [add_assoc (b ⬝ᵥ M *ᵥ b + g ⬝ᵥ M *ᵥ g),rotate h.positive,h.square,S,doubled_score,hp,hn]
  simp only [mulVec_add,add_dotProduct,dotProduct_add]
  ring

end SynchronousBinary.Tsirelson.Split
