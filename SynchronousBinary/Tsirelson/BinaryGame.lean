import SynchronousBinary.Tsirelson.BinaryClosure
import SynchronousBinary.Tsirelson.BinaryConvex

/-! Compactness, suprema over the full strategy classes and the criterion for
a strict gap below one. The supremum over finite strategies need not be attained. -/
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

theorem qc_nonempty : (Qc ι).Nonempty :=
  q_nonempty.mono (q_subset_qs.trans qs_subset_qc)

variable [Fintype ι]

theorem qc_compact : IsCompact (Qc ι) := by
  apply (isCompact_Icc (a := (0 : Table ι)) (b := 1)).of_isClosed_subset qc_closed
  exact fun _ hp => ⟨fun i j a b => qc_nonneg hp i j a b,fun i j a b => qc_le_one hp i j a b⟩

theorem qa_compact : IsCompact (Qa ι) :=
  qc_compact.of_isClosed_subset isClosed_closure qa_subset_qc

theorem score_continuous (g : Rule ι) : Continuous (score g) := by
  unfold score
  fun_prop

theorem win_continuous (g : Rule ι) : Continuous (win g) := by
  unfold win score
  fun_prop

lemma max_value (g : Rule ι) {S : Set (Table ι)} (hc : IsCompact S) (hn : S.Nonempty) :
    ∃ p ∈ S, value g S = win g p := by
  obtain ⟨p,hp,h⟩ := hc.exists_isMaxOn hn (win_continuous g).continuousOn
  refine ⟨p,hp,IsGreatest.csSup_eq ⟨⟨p,hp,rfl⟩,?_⟩⟩
  rintro _ ⟨q,hq,rfl⟩
  exact h hq

lemma win_le (g : Rule ι) {p : Table ι} {S : Set (Table ι)} (hc : IsCompact S) (hp : p ∈ S) :
    win g p ≤ value g S :=
  le_csSup (hc.image (win_continuous g)).bddAbove ⟨_,hp,rfl⟩

theorem finite_value (g : Rule ι) : value g (Q ι) = value g (Qa ι) := by
  have hb : BddAbove (win g '' Q ι) :=
    (qa_compact.image (win_continuous g)).bddAbove.mono (Set.image_mono subset_closure)
  refine le_antisymm (csSup_le (q_nonempty.image _) ?_) (csSup_le (qa_nonempty.image _) ?_)
  · rintro _ ⟨p,hp,rfl⟩
    exact win_le g qa_compact (subset_closure hp)
  · rintro _ ⟨p,hp,rfl⟩
    exact closure_minimal (s := Q ι) (t := {q | win g q ≤ value g (Q ι)})
      (fun q hq => le_csSup hb ⟨q,hq,rfl⟩)
      (isClosed_le (win_continuous g) continuous_const) hp

omit [Fintype ι] in
lemma answer_bound (g : Rule ι) (hg : Valid g) {p : Table ι} (hp : p ∈ Qc ι) (i j : ι) :
    (∑ a, ∑ b, (g i j a b : ℝ) * p i j a b) ≤ 1 := by
  rw [← qc_sum hp i j]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_of_le_one_left (qc_nonneg hp i j a b) (by exact_mod_cast (hg i j a b).2)

omit [Fintype ι] in
lemma answer_strict (g : Rule ι) {p : Table ι} (hp : p ∈ Qc ι) (i j : ι)
    (h : ∀ a b, g i j a b < 1) :
    (∑ a, ∑ b, (g i j a b : ℝ) * p i j a b) < 1 := by
  have pos : ∃ a b, 0 < p i j a b := by
    by_contra! hh
    have ht := sum_nonpos (s := univ) fun a _ => sum_nonpos (s := univ) fun b _ => hh a b
    rw [qc_sum hp i j] at ht
    exact one_pos.not_ge ht
  obtain ⟨a,b,hp'⟩ := pos
  have hle (x y) : (g i j x y : ℝ) * p i j x y ≤ p i j x y :=
    mul_le_of_le_one_left (qc_nonneg hp i j x y) (by exact_mod_cast (h x y).le)
  rw [← qc_sum hp i j]
  exact sum_lt_sum (fun x _ => sum_le_sum fun y _ => hle x y) ⟨a,mem_univ _,
    sum_lt_sum (fun y _ => hle a y) ⟨b,mem_univ _,
      mul_lt_of_lt_one_left hp' (by exact_mod_cast h a b)⟩⟩

variable [Nonempty ι]
lemma win_strict (g : Rule ι) (hg : Valid g) {p : Table ι} (hp : p ∈ Qc ι)
    (i j : ι) (h : ∀ a b, g i j a b < 1) : win g p < 1 := by
  have he : (∑ _i : ι, ∑ _j : ι, (1:ℝ)) = (Fintype.card ι : ℝ)^2 := by
    simp [pow_two]
  unfold win score
  rw [div_lt_iff₀ (by positivity),one_mul,← he]
  exact sum_lt_sum (fun x _ => sum_le_sum fun y _ => answer_bound g hg hp x y)
    ⟨i,mem_univ _,sum_lt_sum (fun y _ => answer_bound g hg hp i y)
      ⟨j,mem_univ _,answer_strict g hp i j h⟩⟩

theorem gap_of_score (g : Rule ι) (hg : Valid g) (i j : ι) (h : ∀ a b, g i j a b < 1)
    {p : Table ι} (hp : p ∈ Qc ι) (hs : ∀ q ∈ Qa ι, score g q < score g p) :
    GameGap g ∧ value g (Qa ι) < win g p := by
  obtain ⟨x,hx,hx'⟩ := max_value g qa_compact qa_nonempty
  obtain ⟨y,hy,hy'⟩ := max_value g qc_compact qc_nonempty
  have hgap : value g (Qa ι) < win g p := by
    rw [hx']
    exact div_lt_div_of_pos_right (hs x hx) (by positivity : 0 < (Fintype.card ι : ℝ)^2)
  exact ⟨⟨finite_value g,hgap.trans_le (win_le g qc_compact hp),
    hy'.trans_lt (win_strict g hg hy i j h)⟩,hgap⟩

end SynchronousBinary.Tsirelson.Binary
