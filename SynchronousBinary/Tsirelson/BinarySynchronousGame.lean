import SynchronousBinary.Tsirelson.BinaryBell
import SynchronousBinary.Tsirelson.BinaryPenalty

/-! From a synchronous separating point to a game with a symmetric acceptance
rule. Both players remain free to use nonsynchronous strategies. -/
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
variable [DecidableEq ι]

def syncGame (g : Rule ι) (t : ℚ) : Rule ι := fun i j a b =>
  if i = j then (if a = b then 1 else 0) else rescale g t i j a b

theorem sync_rule {g : Rule ι} (hg : ∀ i j a b, g i j a b = g j i b a)
    {t : ℚ} (ht : Large g t) : SynchronousRule (syncGame g t) := by
  refine ⟨fun i a b => by simp [syncGame],?_,?_⟩
  · intro i j a b
    by_cases h : i = j
    · subst j; simp [syncGame,eq_comm]
    simp only [syncGame,if_neg h,if_neg (Ne.symm h),rescale,hg i j a b]
  · intro i j h a b
    simpa only [syncGame,if_neg h] using ht.strict i j a b

theorem valid_of_sync {g : Rule ι} (h : SynchronousRule g) : Valid g := by
  intro i j a b
  by_cases he : i = j
  · subst j
    rw [h.1]
    split <;> norm_num
  exact ⟨(h.2.2 _ _ he a b).1.le,(h.2.2 _ _ he a b).2.le⟩

lemma sync_pair (g : Rule ι) (hg : ∀ i a b, g i i a b = 0) (t : ℚ) {p : Table ι}
    (hp : p ∈ Qc ι) (i j : ι) :
    (∑ a, ∑ b, (syncGame g t i j a b : ℝ) * p i j a b) =
      (if j = i then (1:ℝ) else 1/2) - (if j = i then disagree p i else 0) +
        (∑ a, ∑ b, (g i j a b : ℝ) * p i j a b) / t := by
  by_cases he : i = j
  · subst j
    have h := qc_sum hp i i
    simp only [Fintype.sum_bool] at h
    simp [syncGame,disagree,hg]
    linarith
  simp only [syncGame,if_neg he,if_neg (Ne.symm he),sub_zero]
  exact score_pair _ _ hp i j

variable [Fintype ι]

theorem sync_score (g : Rule ι) (hg : ∀ i a b, g i i a b = 0) (t : ℚ) {p : Table ι}
    (hp : p ∈ Qc ι) :
    score (syncGame g t) p =
      (∑ i : ι, ∑ j : ι, if j = i then (1:ℝ) else 1/2) - defect p + score g p / t := by
  simp only [score,sync_pair g hg t hp,sum_add_distrib,sum_sub_distrib,← sum_div,
    sum_ite_eq',mem_univ,if_true,defect]

theorem synchronous_game_of_separation [Nontrivial ι] {p : Table ι} (hp : p ∈ Qc ι)
    (hs : SynchronousTable p) (hn : p ∉ Qa ι) :
    ∃ g : Rule ι, Valid g ∧ SynchronousRule g ∧ GameGap g ∧ value g (Qa ι) < win g p := by
  obtain ⟨g,hg⟩ := rational_bell hp hn
  obtain ⟨f,h₀,hf,he⟩ := symmetric_off g
  obtain ⟨r,hr⟩ := penalize f (score f p) (by
    intro q hq h
    rw [he _ h,he _ hs]
    exact mul_lt_mul_of_pos_left (hg q hq) (by norm_num))
  obtain ⟨t,ht,ht'⟩ := large_scale f r
  have h := sync_rule hf ht
  have hv := valid_of_sync h
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  refine ⟨syncGame f t,hv,h,gap_of_score _ hv i j (fun a b => (h.2.2 i j hij a b).2) hp ?_⟩
  intro q hq
  have hpos : 0 < (t:ℝ) := by exact_mod_cast ht.1
  rw [sync_score f h₀ t (qa_subset_qc hq),sync_score f h₀ t hp,(defect_zero hp).mpr hs,sub_zero]
  have hz := div_lt_div_of_pos_right (hr t hpos ht' q hq) hpos
  rw [sub_div,mul_div_cancel_left₀ _ hpos.ne'] at hz
  linarith only [hz]

end SynchronousBinary.Tsirelson.Binary
