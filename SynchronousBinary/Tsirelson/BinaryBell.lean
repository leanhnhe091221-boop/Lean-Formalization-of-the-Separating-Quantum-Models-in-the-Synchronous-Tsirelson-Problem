import SynchronousBinary.Tsirelson.BinaryGame
import Mathlib.Analysis.LocallyConvex.Separation

/-! Rational separation in all four probability coordinates. The same positive
affine transformation of all coefficients preserves the ranking of strategies. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open Finset

abbrev Entry (ι : Type) := ι × ι × Bool × Bool

def atEntry {R : Type} (f : ι → ι → Bool → Bool → R) (e : Entry ι) : R :=
  f e.1 e.2.1 e.2.2.1 e.2.2.2

variable [Fintype ι]

lemma score_eq (g : Rule ι) (p : Table ι) :
    score g p = ∑ e : Entry ι, ((atEntry g e : ℚ) : ℝ) * atEntry p e := by
  simp only [Entry, Fintype.sum_prod_type, score, atEntry]

lemma expand (f : Table ι →L[ℝ] ℝ) :
    ∃ w : Entry ι → ℝ, ∀ p : Table ι, f p = ∑ e, w e * atEntry p e := by
  classical
  let z (e : Entry ι) : Table ι := fun i j a b => if e = (i,j,a,b) then 1 else 0
  refine ⟨fun e => f (z e), fun p => ?_⟩
  have he : p = ∑ e, atEntry p e • z e := by
    funext i j a b
    simp [Finset.sum_apply,z,atEntry]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem rational_bell {p : Table ι} (hp : p ∈ Qc ι) (hn : p ∉ Qa ι) :
    ∃ g : Rule ι, ∀ q ∈ Qa ι, score g q < score g p := by
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point qa_convex qa_compact.isClosed hn
  obtain ⟨w,hw⟩ := expand f
  let N : ℝ := Fintype.card (Entry ι)
  have hN : 0 < N+1 := by unfold N; positivity
  let δ := (f p-r)/(N+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hr) hN
  have he : δ * (N+1) = f p-r := div_mul_cancel₀ _ hN.ne'
  choose c hc using fun e => exists_rat_btwn (lt_add_of_pos_right (w e) hd)
  let g : Rule ι := fun i j a b => c (i,j,a,b)
  have h₀ : f p ≤ score g p := by
    rw [hw,score_eq]
    exact sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (hc e).1.le (qc_nonneg hp _ _ _ _)
  refine ⟨g,fun q hq => ?_⟩
  have hb : score g q ≤ f q + N*δ := by
    rw [hw,score_eq]
    calc
      _ ≤ ∑ e, (w e * atEntry q e + δ) := by
        apply sum_le_sum
        intro e _
        have h0 : 0 ≤ atEntry q e := qc_nonneg (qa_subset_qc hq) _ _ _ _
        have h1 : atEntry q e ≤ 1 := qc_le_one (qa_subset_qc hq) _ _ _ _
        change (c e : ℝ)*atEntry q e ≤ _
        linarith only [mul_le_mul_of_nonneg_right (hc e).2.le h0,
          mul_le_mul_of_nonneg_left h1 hd.le]
      _ = _ := by simp [N,sum_add_distrib]
  linarith only [h₀,hb,hf q hq,he,hd]

def rescale (g : Rule ι) (t : ℚ) : Rule ι := fun i j a b => 1/2 + g i j a b / t

def Large (g : Rule ι) (t : ℚ) : Prop := 0 < t ∧ ∀ i j a b, 2 * |g i j a b| < t

theorem large_scale (g : Rule ι) (r : ℝ) : ∃ t : ℚ, Large g t ∧ r < t := by
  let f : Entry ι → ℚ := fun e => 2 * |atEntry g e|
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  obtain ⟨t,ht⟩ := exists_rat_gt (max (max (0:ℝ) (m:ℝ)) r)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  obtain ⟨h₀,h₃⟩ := max_lt_iff.mp h₁
  have ht' : m < t := by exact_mod_cast h₃
  refine ⟨t,⟨by exact_mod_cast h₀,fun i j a b => ?_⟩,h₂⟩
  exact (show f (i,j,a,b) ≤ m from hm (Set.mem_range_self _)).trans_lt ht'

omit [Fintype ι] in
theorem Large.strict {g : Rule ι} {t : ℚ} (h : Large g t) (i j : ι) (a b : Bool) :
    0 < rescale g t i j a b ∧ rescale g t i j a b < 1 := by
  have h₁ : -(1/2:ℚ) < g i j a b / t := (lt_div_iff₀ h.1).mpr
    (by linarith [h.2 i j a b,neg_le_abs (g i j a b)])
  have h₂ : g i j a b / t < (1/2:ℚ) := (div_lt_iff₀ h.1).mpr
    (by linarith [h.2 i j a b,le_abs_self (g i j a b)])
  unfold rescale
  constructor <;> linarith

omit [Fintype ι] in
lemma score_pair (g : Rule ι) (t : ℚ) {p : Table ι} (hp : p ∈ Qc ι) (i j : ι) :
    (∑ a, ∑ b, (rescale g t i j a b : ℝ) * p i j a b) =
      1/2 + (∑ a, ∑ b, (g i j a b : ℝ) * p i j a b) / (t : ℝ) := by
  simp only [rescale,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,add_mul,
    div_mul_eq_mul_div,sum_add_distrib,← sum_div,← mul_sum,qc_sum hp,mul_one]

theorem rescale_score (g : Rule ι) (t : ℚ) {p : Table ι} (hp : p ∈ Qc ι) :
    score (rescale g t) p = (∑ _i : ι, ∑ _j : ι, (1/2 : ℝ)) + score g p / (t:ℝ) := by
  simp only [score, score_pair g t hp, sum_add_distrib,← sum_div]

theorem game_of_separation [Nonempty ι] {p : Table ι} (hp : p ∈ Qc ι) (hn : p ∉ Qa ι) :
    ∃ g : Rule ι, (∀ i j a b, 0 < g i j a b ∧ g i j a b < 1) ∧
      GameGap g ∧ value g (Qa ι) < win g p := by
  obtain ⟨g,hg⟩ := rational_bell hp hn
  obtain ⟨t,ht,_⟩ := large_scale g 0
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨rescale g t,ht.strict,gap_of_score _ (fun i j a b =>
    ⟨(ht.strict i j a b).1.le,(ht.strict i j a b).2.le⟩) i i
    (fun a b => (ht.strict i i a b).2) hp ?_⟩
  intro q hq
  rw [rescale_score _ _ (qa_subset_qc hq),rescale_score _ _ hp]
  exact add_lt_add_right (div_lt_div_of_pos_right (hg q hq) (by exact_mod_cast ht.1)) _

end SynchronousBinary.Tsirelson.Binary
