import SynchronousBinary.Tsirelson.BinaryGame
import SynchronousBinary.NormalCommutingMomentCorrespondence

/-! Moving the diagonal coefficients to unequal questions and charging for
failure of synchrony on the entire approximate quantum set. -/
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
variable [Fintype ι]

def defect (p : Table ι) : ℝ := ∑ i, disagree p i

lemma defect_continuous : Continuous (defect (ι := ι)) := by
  unfold defect disagree
  fun_prop

lemma defect_nonneg {p : Table ι} (hp : p ∈ Qc ι) : 0 ≤ defect p :=
  sum_nonneg fun i _ => add_nonneg (qc_nonneg hp i i _ _) (qc_nonneg hp i i _ _)

lemma defect_zero {p : Table ι} (hp : p ∈ Qc ι) : defect p = 0 ↔ SynchronousTable p := by
  constructor
  · intro h
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := disagree p)
      (fun i _ => add_nonneg (qc_nonneg hp i i _ _) (qc_nonneg hp i i _ _))).mp h
    apply (physical_synchrony_iff p (.inr (.inr hp))).mpr
    intro i a b hab
    have hi := hh i (mem_univ _)
    unfold disagree at hi
    cases a <;> cases b
    · exact (hab rfl).elim
    · linarith [qc_nonneg hp i i false true,qc_nonneg hp i i true false]
    · linarith [qc_nonneg hp i i false true,qc_nonneg hp i i true false]
    · exact (hab rfl).elim
  · intro h
    exact sum_eq_zero fun i _ => by
      rw [disagree,h.synchronous _ _ _ (by decide),h.synchronous _ _ _ (by decide),add_zero]

theorem penalize (g : Rule ι) (b : ℝ)
    (h : ∀ q ∈ Qa ι, SynchronousTable q → score g q < b) :
    ∃ r : ℝ, ∀ t : ℝ, 0 < t → r < t → ∀ q ∈ Qa ι, score g q - t * defect q < b := by
  let B := Qa ι ∩ {q | b ≤ score g q}
  have hB : IsCompact B := qa_compact.inter_right (isClosed_le continuous_const (score_continuous g))
  by_cases hn : B.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hB.exists_isMinOn hn defect_continuous.continuousOn
    obtain ⟨y,hy,hmax⟩ := qa_compact.exists_isMaxOn qa_nonempty (score_continuous g).continuousOn
    have hd : 0 < defect p :=
      (defect_nonneg (qa_subset_qc hp.1)).lt_of_ne (fun e =>
        (h p hp.1 ((defect_zero (qa_subset_qc hp.1)).mp e.symm)).not_ge hp.2)
    refine ⟨(score g y - b) / defect p, fun t ht hr q hq => ?_⟩
    by_cases hb : b ≤ score g q
    · have ha : score g q ≤ score g y := hmax hq
      have hz : defect p ≤ defect q := hmin (show q ∈ B from ⟨hq,hb⟩)
      exact (sub_lt_iff_lt_add').mpr (by
        linarith only [(div_lt_iff₀ hd).mp hr,ha,mul_le_mul_of_nonneg_left hz ht.le])
    exact (sub_le_self _ (mul_nonneg ht.le (defect_nonneg (qa_subset_qc hq)))).trans_lt
      (lt_of_not_ge hb)
  refine ⟨0,fun t ht _ q hq => ?_⟩
  exact (sub_le_self _ (mul_nonneg ht.le (defect_nonneg (qa_subset_qc hq)))).trans_lt
    (lt_of_not_ge (fun hb => hn ⟨q,hq,hb⟩))

def swapRule (g : Rule ι) : Rule ι := fun i j a b => g j i b a

lemma score_swap (g : Rule ι) {p : Table ι} (hp : SynchronousTable p) :
    score (swapRule g) p = score g p := by
  unfold score
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg ((g i j a b : ℝ) * ·) (hp.exchange j i b a)

lemma score_add (g f : Rule ι) (p : Table ι) : score (g + f) p = score g p + score f p := by
  simp only [score,Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]

variable [DecidableEq ι]

/-- For each first question, relocate the two agreement scores to its marginal
on one other question. This avoids any choice of ordering of the questions. -/
def off (g : Rule ι) (k : ι → ι) : Rule ι := fun i j a b =>
  (if j = i then 0 else g i j a b) + (if j = k i then g i i a a else 0)

lemma off_score (g : Rule ι) (k : ι → ι) {p : Table ι} (hp : SynchronousTable p) :
    score (off g k) p = score g p := by
  let X i j := ∑ a, ∑ b, (g i j a b : ℝ)*p i j a b
  have diag (i j) : (∑ a, ∑ b, (g i i a a : ℝ) * p i j a b) = X i i := by
    have e (a : Bool) : ∑ b, p i j a b = p i i a a := by
      rw [Fintype.sum_bool,add_comm,hp.alice]
      cases a
      · rw [hp.synchronous _ false true (by decide), add_zero]
      · rw [hp.synchronous _ true false (by decide), zero_add]
    simp only [← mul_sum,e]
    simp [X,hp.synchronous i true false (by decide),hp.synchronous i false true (by decide)]
  have eq (i j) : (∑ a, ∑ b, (off g k i j a b : ℝ) * p i j a b) =
      X i j - (if j = i then X i i else 0) + (if j = k i then X i i else 0) := by
    simp only [off,Rat.cast_add,add_mul,sum_add_distrib]
    congr 1
    · by_cases h : j = i
      · subst j; simp
      · simp [h,X]
    · by_cases h : j = k i
      · simpa only [if_pos h] using diag i j
      · simp [h]
  unfold score
  simp only [eq,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sub_add_cancel]
  rfl

theorem symmetric_off [Nontrivial ι] (g : Rule ι) :
    ∃ f : Rule ι, (∀ i a b, f i i a b = 0) ∧ (∀ i j a b, f i j a b = f j i b a) ∧
      ∀ p : Table ι, SynchronousTable p → score f p = 2 * score g p := by
  choose k hk using fun i : ι => exists_ne i
  let h := off g k
  refine ⟨h + swapRule h,?_,?_,?_⟩
  · intro i a b
    simp [swapRule,h,off,(hk i).symm]
  · intro i j a b
    exact add_comm _ _
  · intro p hp
    rw [score_add,score_swap _ hp,off_score _ _ hp,two_mul]

end SynchronousBinary.Tsirelson.Binary
