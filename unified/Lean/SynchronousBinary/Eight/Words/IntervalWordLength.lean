import SynchronousBinary.Eight.Words.IntervalWordDefinitions
import Mathlib.Tactic

/-! Exact lengths and uniform rounding bounds for the constructed intervals. -/
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

lemma period_length (l : ℕ) (hl : 0<l) : (period l).length=l := by
  simp [period]
  omega

lemma repeated_length (w : List Bool) (n : ℕ) :
    (List.replicate n w).flatten.length=n*w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

lemma body_length (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) :
    (body S p R).length=∑ l∈S, repetitions (p l) l R*l := by
  rw [body,List.length_flatMap]
  simp only [repeated_length]
  have h : ∀ l∈S.sort (· ≤ ·), repetitions (p l) l R*(period l).length=
      repetitions (p l) l R*l := by
    intro l hl
    rw [period_length l (hS l (by simpa using hl))]
  rw [List.map_congr_left h]
  rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.sort_eq]
  rfl

lemma prefix_length (R : ℕ) : (markerPrefix R).length=3+3*R := by
  simp [markerPrefix]
  omega

lemma suffix_length_bounds (first : Bool) :
    3≤(suffix first).length ∧ (suffix first).length≤4 := by
  cases first <;> decide

lemma interval_length (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) :
    (interval S p R first).length=3+3*R+(suffix first).length+(body S p R).length := by
  simp [interval,prefix_length,Nat.add_assoc]

lemma interval_length_pos (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) :
    0<(interval S p R first).length := by
  rw [interval_length]
  omega

lemma repetitions_error (p : ℝ) (l R : ℕ) (hp : 0≤p) (hl : 0<l) :
    0≤(R:ℝ)^2*p-(repetitions p l R:ℝ)*l ∧
    (R:ℝ)^2*p-(repetitions p l R:ℝ)*l<l := by
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  have hlo := Nat.floor_le (show 0≤(R:ℝ)^2*p/l by positivity)
  have hhi := Nat.lt_floor_add_one ((R:ℝ)^2*p/l)
  rw [le_div_iff₀ hlr] at hlo
  rw [div_lt_iff₀ hlr] at hhi
  change 0≤(R:ℝ)^2*p-⌊(R:ℝ)^2*p/l⌋₊*l ∧
    (R:ℝ)^2*p-⌊(R:ℝ)^2*p/l⌋₊*l<l
  constructor <;> nlinarith

theorem body_length_error (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1) :
    0≤(R:ℝ)^2-(body S p R).length ∧
    (R:ℝ)^2-(body S p R).length≤∑ l∈S, (l:ℝ) := by
  have he : (R:ℝ)^2-(body S p R).length=
      ∑ l∈S, ((R:ℝ)^2*p l-(repetitions (p l) l R:ℝ)*l) := by
    rw [body_length S p R hS,Nat.cast_sum,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hsum,mul_one]
    simp only [Nat.cast_mul]
  rw [he]
  exact ⟨Finset.sum_nonneg (fun l hl => (repetitions_error (p l) l R (hp l hl) (hS l hl)).1),
    Finset.sum_le_sum (fun l hl => (repetitions_error (p l) l R (hp l hl) (hS l hl)).2.le)⟩

theorem interval_length_error (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1) :
    |((interval S p R first).length:ℝ)-(R:ℝ)^2|≤
      3*(R:ℝ)+7+∑ l∈S, (l:ℝ) := by
  obtain ⟨hb0,hb1⟩ := body_length_error S p R hS hp hsum
  obtain ⟨_,hs⟩ := suffix_length_bounds first
  have hsr : ((suffix first).length:ℝ)≤4 := by exact_mod_cast hs
  have hsn : (0:ℝ)≤(suffix first).length := Nat.cast_nonneg _
  have hsum0 : 0≤∑ l∈S, (l:ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [interval_length]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) R]

lemma word_length (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    (word m S p R).length=∑ j, (interval S (p j) R (j.val == 0)).length := by
  simp [word,List.length_flatten,List.map_ofFn,List.sum_ofFn]

theorem word_mixed (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    true∈word m S p R ∧ false∈word m S p R := by
  have hi : interval S (p ⟨0,hm⟩) R true ∈
      List.ofFn (fun j : Fin m => interval S (p j) R (j.val == 0)) := by
    exact List.mem_ofFn.mpr ⟨⟨0,hm⟩,rfl⟩
  constructor
  · exact List.mem_flatten.mpr ⟨_,hi,by simp [interval,markerPrefix]⟩
  · exact List.mem_flatten.mpr ⟨_,hi,by simp [interval,markerPrefix]⟩

theorem word_length_error (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
      (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) := by
  have he : ((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2=
      ∑ j : Fin m, (((interval S (p j) R (j.val == 0)).length:ℝ)-(R:ℝ)^2) := by
    simp [word_length,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j : Fin m, |((interval S (p j) R (j.val == 0)).length:ℝ)-(R:ℝ)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) :=
      Finset.sum_le_sum (fun j _ => interval_length_error S (p j) R _ hS (hp j) (hsum j))
    _ = _ := by simp [mul_add]

end SynchronousBinary.IntervalWord
