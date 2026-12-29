import SynchronousBinary.Tsirelson.Increasing
import SynchronousBinary.Tsirelson.Nonclosure
import SynchronousBinary.Tsirelson.Dimension
import SynchronousBinary.Tsirelson.Small
import SynchronousBinary.Tsirelson.Rational
import SynchronousBinary.Tsirelson.Recovery
import SynchronousBinary.Tsirelson.Cycle
import SynchronousBinary.SixQuestionSeparation

/-! §§1, 3 and 6. Endpoints stated separately from implications. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
variable {n k : ℕ}

theorem approximation_le_four (hn : 1 ≤ n) (h4 : n ≤ 4) : Cqa n = Cqc n :=
  (E_iff_eq n).mp (E_down hn h4 E_four)

theorem equality_of_exact (he : Exact n) : Cq n = Cqa n ∧ Cqa n = Cqc n := by
  have h := (exact_iff_eq n).mp he
  have h' : Cqc n ⊆ Cq n := h.ge
  exact ⟨Set.Subset.antisymm (Cq_sub_Cqa n) ((Cqa_sub_Cqc n).trans h'),
    Set.Subset.antisymm (Cqa_sub_Cqc n) (h'.trans (Cq_sub_Cqa n))⟩

theorem equality_le_three (hn : 1 ≤ n) (h3 : n ≤ 3) :
    Cq n = Cqa n ∧ Cqa n = Cqc n :=
  equality_of_exact (exact_down hn h3 exact_three)

theorem nonclosure_ge_five (h : 5 ≤ n) : Cq n ⊂ Cqa n :=
  nonclosure_up (by decide) h five_nonclosure

theorem strict_up (hk : 1 ≤ k) (hkn : k ≤ n) (h : ¬ E k) : Cqa n ⊂ Cqc n :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨Cqa_sub_Cqc n, fun he => h (E_down hk hkn ((E_iff_eq n).mpr he))⟩

theorem not_E_six : ¬ E 6 := by
  obtain ⟨m,hm,hn⟩ := Six.exists_six_nonapproximable_normal_moments
  exact fun h => hn (h m hm)

theorem separation_ge_six (hn : 6 ≤ n) : Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n :=
  ⟨nonclosure_ge_five (by omega),strict_up (by decide) hn not_E_six⟩

theorem obstruction_first_limit : ¬ Recovery.FirstLimitTransfer :=
  fun h => not_E_six (all_E_of_first_limit h 6 (by decide))

theorem obstruction_povm : ¬ Recovery.POVMTransfer :=
  fun h => not_E_six (all_E_of_povm_transfer h 6 (by decide))

/-- The reduction claimed in Theorem 1.4. The two arrows are separate. -/
def CycleReduction : Prop :=
  (E 5 → C) ∧ (C → ∀ h : ℕ, 1 ≤ h → E h)

theorem no_cycle_of_recovery (h : C → Recovery.FirstLimitTransfer) : ¬ C :=
  fun hc => obstruction_first_limit (h hc)

theorem no_five_of_reduction (h : CycleReduction) : ¬ E 5 :=
  fun he => not_E_six (h.2 (h.1 he) 6 (by decide))

theorem witness_of_not_E {k : ℕ} (h : ¬ E k) :
    ∃ m ∈ D k, ¬ MatrixApproximable m := by
  unfold E at h
  push Not at h
  exact h

theorem rational_gap_of_reduction (h : CycleReduction) :
    ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m := by
  obtain ⟨m,hm,hn⟩ := witness_of_not_E (no_five_of_reduction h)
  exact rational_five_gap hm hn

def Dichotomy : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → Cq n = Cqa n ∧ Cqa n = Cqc n) ∧
  (∀ n : ℕ, 5 ≤ n → Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n)

theorem dichotomy_iff : Dichotomy ↔ Exact 4 ∧ ¬ E 5 := by
  constructor
  · rintro ⟨small,large⟩
    have hs := small 4 (by decide) le_rfl
    exact ⟨(exact_iff_eq 4).mpr (hs.1.trans hs.2), fun h =>
      (Set.ssubset_iff_subset_ne.mp (large 5 le_rfl).2).2 ((E_iff_eq 5).mp h)⟩
  · rintro ⟨h4,h5⟩
    exact ⟨fun _ hn h => equality_of_exact (exact_down hn h h4), fun _ h =>
      ⟨nonclosure_ge_five h, strict_up (by decide) h h5⟩⟩

end SynchronousBinary.Tsirelson
