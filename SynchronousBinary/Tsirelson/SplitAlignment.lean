import SynchronousBinary.Tsirelson.SplitCoordinates
import SynchronousBinary.Tsirelson.SplitDiagonal

/-! A common Pauli frame and near-identity changes of basis give the
mixed-pairing estimate required in the proof of Lemma 5.2. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder
open Weighted (MQ utrace)
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

theorem bil_abs_bound {A : Type*} [Ring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} (L : Matrix ι ι ℝ) {P Q : ι → A} {r : ℝ}
    (h : ∀ i j, |(τ (P i * Q j)).re| ≤ r) :
    |bil τ L P Q| ≤ (∑ i, ∑ j, |L i j|) * r := by
  unfold bil
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem divided_score {A : Type*} [Ring A] [Algebra ℂ A]
    (h : Frame M s x y) (τ : Half A →ₗ[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (W V : ι → Half A) {t : ℝ} (hp : 0 < t)
    (he : ∀ i, W i = carrier (s i) (x i) (y i) + (t:ℂ) • V i) :
    score τ M V = score τ M W / t^2 := by
  let U := fun i => carrier (A:=A) (s i) (x i) (y i)
  have ee : W-U = (t:ℂ) • V := by
    funext i
    simp only [Pi.sub_apply,he,U,Pi.smul_apply,add_sub_cancel_left]
  rw [← score_translate h.positive ht h.carrier_kernel W, ee,score_smul]
  field_simp

/-- The changes of basis have the form `1+t rᵢ`. Only second moments
of the scaled errors and their products are bounded. -/
def Aligned (s x y : ι → ℝ) (t K : ℝ)
    (u : ℕ → ℕ) (hu : ∀ k, 0 < u k)
    (Y : ι ⊕ ι → MQ u) (W r : ι → Half (MQ u)) : Prop :=
  ∀ i, let B := carrier (A:=MQ u) (s i) (x i) (y i)
       let D := rotated (x i) (y i) (Y (.inl i)) (Y (.inr i))
       let Q := B + (t:ℂ) • D
       let U := 1 + (t:ℂ) • r i
       U * star U = 1 ∧ W i = U * Q * star U ∧
       ∀ j w, w = (1:ℝ) ∨ w = -1 →
         Products (halfTrace (utrace u hu)) Q D (test (x i) (y i) w (Y j)) (r i) K

/-- Remaining stability step for the comparison tuples. -/
def FrameAlignment (M : Matrix ι ι ℝ) (s x y : ι → ℝ) : Prop :=
  ∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ X : ι ⊕ ι → A, (∀ i, IsSelfAdjoint (X i)) →
    ∀ R : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Z : ι → MQ d),
      (∀ i, IsSelfAdjoint (Z i)) →
      (∀ i k, (utrace d hd (Z i ^ k)).re =
        (mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) k).re) →
      score (utrace d hd) M Z / t^2 ≤ R →
      ∃ (u : ℕ → ℕ) (hu : ∀ k, 0 < u k) (Y : ι ⊕ ι → MQ u) (W r : ι → Half (MQ u)),
        (∀ i, IsSelfAdjoint (Y i)) ∧
        (∀ i k, (utrace u hu (Y i ^ k)).re = (τ (X i ^ k)).re) ∧
        (∀ i, IsSelfAdjoint (W i)) ∧
        score (halfTrace (utrace u hu)) M W = score (utrace d hd) M Z ∧
        Aligned s x y t K u hu Y W r

theorem Frame.diagonal_error (h : Frame M s x y)
    {u : ℕ → ℕ} {hu : ∀ k, 0 < u k}
    {Y : ι ⊕ ι → MQ u} {W r : ι → Half (MQ u)}
    {t K : ℝ} (hp : 0 < t)
    (hY : ∀ i, IsSelfAdjoint (Y i)) (ha : Aligned s x y t K u hu Y W r)
    (b c f g : ι → MQ u)
    (he : ∀ i, W i = carrier (s i) (x i) (y i) + (t:ℂ) • velocity x y b c f g i)
    (i j : ι ⊕ ι) :
    |(utrace u hu ((Sum.elim (b+c) (b-c) - Y) i * Y j)).re| ≤ t*(4*K) := by
  let σ := halfTrace (utrace u hu)
  have htr : ∀ a b, σ (a*b) = σ (b*a) := half_cyclic _
    (matrixUltratrace_mul_comm u hu (hyperfilter ℕ))
  have htest (l : ι) (w : ℝ) (hw : w = 1 ∨ w = -1) :
      |(utrace u hu ((b l + (w:ℂ) • c l -
        (mid (Y (.inl l)) (Y (.inr l)) + (w:ℂ) • dif (Y (.inl l)) (Y (.inr l)))) * Y j)).re|
        ≤ t*(4*K) := by
    let D := rotated (x l) (y l) (Y (.inl l)) (Y (.inr l))
    let S := carrier (A:=MQ u) (s l) (x l) (y l)
    let T := test (x l) (y l) w (Y j)
    obtain ⟨hunit,hW,hprod⟩ := ha l
    have hD : IsSelfAdjoint D := rotated_sa (hY _) (hY _) _ _
    have hq : IsSelfAdjoint (S + (t:ℂ) • D) := by
      change star _ = _
      simp [star_smul,hD.star_eq,show star S = S from (carrier_sa _ _ _).star_eq]
    have hh := conjugation_error htr S D (velocity x y b c f g l) T (r l) hp
      (test_comm (h.unit l) _ _ _) hunit ((he l).symm.trans hW)
    change (halfTrace (utrace u hu) ((velocity x y b c f g l - D)*T)).re = _ at hh
    unfold velocity D T at hh
    rw [test_difference (h.unit l)] at hh
    rw [hh,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (remainder_bound htr (half_positive u hu)
      (half_real u hu) hq (test_sa _ _ _ (hY j)) (hprod j w hw)) hp.le
  rcases i with i|i
  · simpa only [Complex.ofReal_one,one_smul,mid_add_dif,Pi.sub_apply,Pi.add_apply,
      Sum.elim_inl] using htest i 1 (.inl rfl)
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg,
      mid_sub_dif,Pi.sub_apply,Sum.elim_inr] using htest i (-1) (.inr rfl)

theorem Frame.corner_of_alignment [DecidableEq ι] (h : Frame M s x y)
    (ha : FrameAlignment M s x y) : CornerEstimate M s x y := by
  intro A _ _ _ τ hu ht X hX R ε hε
  obtain ⟨K,_,hall⟩ := ha τ hu ht X hX R
  let C := ∑ i, ∑ j, |S M s x y i j|
  have hlim : Tendsto (fun t : ℝ => C * (t*(4*K))) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (hh.mul_const (4*K)).const_mul C
  have hsmall := hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hall,hsmall,self_mem_nhdsWithin] with t ht' hsmall' hp
  intro d hd Z hZ hl hz
  obtain ⟨u,hu',Y,W,r,hY,hly,hW,hs,ha'⟩ := ht' d hd Z hZ hl hz
  have ht0 : 0 < t := hp
  choose b c f g hb hc hf hg he using
    fun i => coordinates (h.unit i) ht0.ne' (s i) (W i) (hW i)
  refine ⟨u,hu',Y,b,c,f,g,hY,hly,hb,hc,hf,hg,?_,?_⟩
  · rw [divided_score h (halfTrace (utrace u hu'))
      (half_cyclic (utrace u hu') (matrixUltratrace_mul_comm u hu' (hyperfilter ℕ)))
      W (velocity x y b c f g) ht0 he,hs]
  exact (bil_abs_bound _ (h.diagonal_error ht0 hY ha' b c f g he)).trans hsmall'.le

theorem pentagon_of_alignment (ha : FrameAlignment Cycle.M 1 Cycle.x Cycle.y) :
    PentagonSplitting :=
  pentagon_of_corner (Cycle.frame.corner_of_alignment ha)

end SynchronousBinary.Tsirelson.Split
