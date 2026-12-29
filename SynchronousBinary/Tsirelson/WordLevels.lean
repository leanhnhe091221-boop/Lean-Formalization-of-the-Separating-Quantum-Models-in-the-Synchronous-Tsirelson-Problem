import SynchronousBinary.Tsirelson.WordScore
import SynchronousBinary.Tsirelson.ScalarGram
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-! Coordinates on the lower and top word levels in §10.2. Words in
ScalarTrace are stored in reverse order, with new letters prepended. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace

variable {ι : Type*} {m : ι → ℕ} {N : ℕ}

abbrev W (ι : Type*) := List (Option ι)
abbrev low (m : ι → ℕ) (N : ℕ) := Lower (labelCost m N) 1
abbrev high (m : ι → ℕ) (N : ℕ) := TopWord (labelCost m N) 1

def zeros (p : ℕ) : W ι := List.replicate p none
def suffix (u : Pos m) : ℕ := m u.1 - u.2.val
def marked (u : Pos m) (p : ℕ) : W ι :=
  zeros (suffix u - p) ++ some u.1 :: zeros u.2.val

lemma bound (u : Pos m) : u.2.val ≤ m u.1 := Nat.le_of_lt_succ u.2.isLt

lemma zeros_succ (p : ℕ) : zeros (ι := ι) (p+1) = none :: zeros p := List.replicate_succ

lemma marked_succ (u : Pos m) (p : ℕ) (hp : p < suffix u) :
    none :: marked u (p+1) = marked u p := by
  unfold marked
  rw [show suffix u - p = suffix u - (p+1) + 1 by omega,zeros_succ,List.cons_append]


lemma marked_inj {u v : Pos m} {p q : ℕ} (hp : p ≤ suffix u) (hq : q ≤ suffix v)
    (h : marked u p = marked v q) : u = v ∧ p = q := by
  have hi (i j : ι) (a b x y : ℕ) :
      zeros a ++ some i :: zeros x = zeros b ++ some j :: zeros y → i = j ∧ x = y ∧ a = b := by
    induction a generalizing b with
    | zero =>
      cases b with
      | zero =>
        intro he
        obtain ⟨hij,he'⟩ := List.cons.inj he
        exact ⟨Option.some.inj hij,by simpa [zeros] using congrArg List.length he',rfl⟩
      | succ b => simp [zeros_succ,show (zeros 0 : W ι) = [] from rfl]
    | succ a ih =>
      cases b with
      | zero => simp [zeros_succ,show (zeros 0 : W ι) = [] from rfl]
      | succ b =>
        simp only [zeros_succ,List.cons_append,List.cons.injEq,true_and,Nat.succ.injEq]
        exact ih b
  rcases u with ⟨i,k⟩
  rcases v with ⟨j,l⟩
  obtain ⟨hij,hkl,he⟩ := hi _ _ _ _ _ _ h
  cases hij
  cases Fin.ext hkl
  exact ⟨rfl,by omega⟩

variable (hN : ∀ i, 2*m i < N)

lemma marked_mass (u : Pos m) (p : ℕ) (hp : p ≤ suffix u) (hn : ∀ i, 2*m i < N) :
    mass m N (marked u p) + 2*p = 2*N+1 := by
  rw [marked,zeros,zeros,mass_append,mass_zero,mass_cons,weight,mass_zero]
  have := hn u.1
  have := bound u
  unfold suffix at *
  omega


include hN

lemma lower_iff (u : W ι) : ScalarTrace.cost (labelCost m N) u < 1 ↔ mass m N u < 2*N+1 := by
  change Word.cost _ _ < _ ↔ _
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 2*(N:ℝ)+1),cost_mass m hN,one_mul]
  exact_mod_cast Iff.rfl

lemma past_iff (u : W ι) : 1 < ScalarTrace.cost (labelCost m N) u ↔ 2*N+1 < mass m N u := by
  change _ < Word.cost _ _ ↔ _
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 2*(N:ℝ)+1),cost_mass m hN,one_mul]
  exact_mod_cast Iff.rfl

lemma order_iff (u v : W ι) :
    ScalarTrace.cost (labelCost m N) u = ScalarTrace.cost (labelCost m N) v ↔
      mass m N u = mass m N v := by
  change Word.cost _ _ = Word.cost _ _ ↔ _
  rw [← mul_left_inj' (by positivity : (2*(N:ℝ)+1) ≠ 0),cost_mass m hN,cost_mass m hN]
  exact_mod_cast Iff.rfl

def atTop (u : Pos m) : high m N :=
  ⟨marked u 0,by
    have h := marked_mass u 0 (Nat.zero_le _) hN
    exact le_antisymm (le_of_not_gt (fun h' => by have := (past_iff hN _).mp h'; omega))
      (le_of_not_gt (fun h' => by have := (lower_iff hN _).mp h'; omega))⟩

def atLower : (Fin (N+1) ⊕ Σ u : Pos m, Fin (suffix u)) → low m N
  | .inl k => ⟨zeros k.val,(lower_iff hN _).mpr (by rw [zeros,mass_zero]; omega)⟩
  | .inr ⟨u,p⟩ => ⟨marked u (p.val+1),(lower_iff hN _).mpr (by
      have := marked_mass u (p.val+1) p.isLt hN; omega)⟩


lemma decompose {w : W ι} (hw : mass m N w ≤ 2*N+1) :
    (∃ k ≤ N, w = zeros k) ∨ ∃ u : Pos m, ∃ p ≤ suffix u, w = marked u p := by
  rcases below_or_top m hN w hw with h | ⟨i,s,k,hks,rfl⟩
  · exact .inl h
  · refine .inr ⟨⟨i,⟨k,by omega⟩⟩,m i - k - s,by simp only [suffix]; omega,?_⟩
    simp only [marked,suffix,zeros]
    rw [show m i - k - (m i - k - s) = s by omega]

def highEquiv : Pos m ≃ high m N := Equiv.ofBijective (atTop hN) (by
  constructor
  · intro u v he
    exact (marked_inj (Nat.zero_le (suffix u)) (Nat.zero_le (suffix v))
      (congrArg Subtype.val he)).1
  · rintro ⟨w,hw⟩
    have hw' : mass m N w = 2*N+1 := le_antisymm
      (le_of_not_gt fun h => hw.not_gt ((past_iff hN _).mpr h))
      (le_of_not_gt fun h => hw.not_lt ((lower_iff hN _).mpr h))
    rcases decompose hN hw'.le with ⟨k,_,rfl⟩|⟨u,p,hp,rfl⟩
    · rw [zeros,mass_zero] at hw'; omega
    have := marked_mass u p hp hN
    have hp' : p = 0 := by omega
    subst p
    exact ⟨u,rfl⟩)

def lowEquiv : (Fin (N+1) ⊕ Σ u : Pos m, Fin (suffix u)) ≃ low m N :=
  Equiv.ofBijective (atLower hN) (by
    constructor
    · rintro (k|⟨u,p⟩) (l|⟨v,q⟩) he
      · have h : zeros (ι := ι) k.val = zeros l.val := congrArg Subtype.val he
        have h' : k.val = l.val := by simpa [zeros] using congrArg List.length h
        rw [Fin.ext h']
      · have hh : zeros k.val = marked v (q.val+1) := congrArg Subtype.val he
        have h := marked_mass v (q.val+1) q.isLt hN
        rw [← hh,zeros,mass_zero] at h
        omega
      · have hh : zeros l.val = marked u (p.val+1) := congrArg Subtype.val he.symm
        have h := marked_mass u (p.val+1) p.isLt hN
        rw [← hh,zeros,mass_zero] at h
        omega
      · obtain ⟨rfl,hpq⟩ := marked_inj (u := u) (v := v) (p := p.val+1) (q := q.val+1)
          p.isLt q.isLt (congrArg Subtype.val he)
        rw [Fin.ext (Nat.succ.inj hpq)]
    · rintro ⟨w,hw⟩
      have h := (lower_iff hN w).mp hw
      rcases decompose hN h.le with ⟨k,hk,rfl⟩|⟨u,p,hp,rfl⟩
      · exact ⟨.inl ⟨k,by omega⟩,rfl⟩
      · cases p with
        | zero => have := marked_mass u 0 hp hN; omega
        | succ p => exact ⟨.inr ⟨u,⟨p,hp⟩⟩,rfl⟩)

variable [Fintype ι]

theorem lower_sum [Fintype (low m N)] {M : Type*} [AddCommMonoid M] (f : W ι → M) :
    (∑ w : low m N, f w.val) =
      (∑ k ∈ range (N+1), f (zeros k)) +
        ∑ u : Pos m, ∑ p ∈ range (suffix u), f (marked u (p+1)) := by
  rw [← Equiv.sum_comp (lowEquiv hN),Fintype.sum_sum_type,Fintype.sum_sigma]
  change (∑ k : Fin (N+1), f (zeros k.val)) +
    (∑ u : Pos m, ∑ p : Fin (suffix u), f (marked u (p.val+1))) = _
  simp only [← Fin.sum_univ_eq_sum_range]

end SynchronousBinary.Tsirelson.Word.Level
