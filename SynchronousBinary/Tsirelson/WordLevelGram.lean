import SynchronousBinary.Tsirelson.WordLevels

/-! Exact blocks of the Gram recursion on the levels of (10.4). -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
variable {m : ι → ℕ} {N : ℕ} {η : ℝ}
variable [Fintype (low m N)] [Fintype (high m N)]
variable (F : Frame (labelCost m N) 1 η A) (hN : ∀ i, 2*m i < N)

def topColumn (u : Pos m) := F.U (atTop hN u)
def Q (u v : Pos m) := F.Q (atTop hN u) (atTop hN v)

lemma cornerQ (u v : Pos m) : F.e * Q F hN u v * F.e = Q F hN u v :=
  F.Q_corner _ _
lemma leftQ (u v : Pos m) : F.e * Q F hN u v = Q F hN u v := by
  calc
    _ = F.e * (F.e * Q F hN u v * F.e) := by rw [cornerQ]
    _ = _ := by rw [← mul_assoc,← mul_assoc,F.ep.isIdempotentElem.eq,cornerQ]

lemma rightQ (u v : Pos m) : Q F hN u v * F.e = Q F hN u v := by
  simpa only [leftQ] using cornerQ F hN u v

lemma diagQ (u : Pos m) : Q F hN u u = X (topColumn F hN) u := rfl
lemma traceQ (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a)) (u v : Pos m) :
    σ (Q F hN u v * Q F hN v u) =
      σ (Y (topColumn F hN) u * Y (topColumn F hN) v) :=
  (trace_moments σ cyc (topColumn F hN) u v).2.2.symm

include hN

omit [Fintype (low m N)] [Fintype (high m N)] in
lemma more_marked (i : ι) (u : Pos m) (p : ℕ) (hp : p ≤ suffix u) :
    1 < ScalarTrace.cost (labelCost m N) (some i :: marked u p) := by
  rw [past_iff hN,mass_cons,weight]
  have := marked_mass u p hp hN
  have := hN i
  have := hN u.1
  unfold suffix at hp
  omega

include F
lemma diff_mass {u v : W ι} (h : mass m N u ≠ mass m N v) : F.G u v = 0 :=
  F.G_cost _ _ (fun h' => h ((order_iff hN _ _).mp h'))

lemma cross (a : Option ι) (k : ℕ) (u : Pos m) (p : ℕ) (hp : p ≤ suffix u) :
    F.G (a :: zeros k) (a :: marked u p) = 0 ∧
    F.G (a :: marked u p) (a :: zeros k) = 0 := by
  have := marked_mass u p hp hN
  constructor <;> apply diff_mass F hN <;> rw [mass_cons,mass_cons,zeros,mass_zero] <;> omega

lemma more_zero (a : Option ι) (v : W ι) : F.G (a :: zeros N) v = 0 := by
  apply F.G_past_left
  rw [past_iff hN,mass_cons,zeros,mass_zero]
  cases a with
  | none => rw [weight]; omega
  | some i => rw [weight]; have := hN i; omega

variable [Fintype ι] [DecidableEq ι]

/-- On a nonempty exceptional level the entire residual multiplicity is p,
including all cross terms of the compression. -/
theorem marked_eq (u v : Pos m) (p : ℕ) (hu : p ≤ suffix u) (hv : p ≤ suffix v) :
    F.G (marked u p) (marked v p) =
      (if u = v then (p:ℝ) • F.e else 0) + Q F hN u v := by
  induction p with
  | zero =>
    simp only [Nat.cast_zero,zero_smul,ite_self,zero_add]
    exact F.G_top (atTop hN u) (atTop hN v)
  | succ p ih =>
    have hl := (lower_iff hN _).mpr (show mass m N (marked u (p+1)) < 2*N+1 by
      have := marked_mass u _ hu hN; omega)
    have hx (i : ι) : F.G (some i :: marked u (p+1)) (some i :: marked v (p+1)) = 0 :=
      F.G_past_left (more_marked hN i u _ hu) _
    have he : marked u (p+1) = marked v (p+1) ↔ u = v :=
      ⟨fun h => (marked_inj hu hv h).1,fun h => by rw [h]⟩
    rw [F.G_lower _ _ hl,Fintype.sum_option,marked_succ u p hu,marked_succ v p hv,
      ih (by omega) (by omega),Nat.cast_succ,add_smul,one_smul]
    simp only [hx,sum_const_zero,add_zero,he]
    split <;> abel

omit [Fintype ι] [DecidableEq ι] in
lemma marked_ne (u v : Pos m) {p q : ℕ} (hu : p ≤ suffix u) (hv : q ≤ suffix v)
    (hne : p ≠ q) : F.G (marked u p) (marked v q) = 0 := by
  apply diff_mass F hN
  have := marked_mass u _ hu hN
  have := marked_mass v _ hv hN
  omega


omit F hN in
def next (u : Pos m) (p : ℕ) : Option ι :=
  if p = u.2.val then some u.1 else none

omit F hN in
def visit (a : Option ι) (p : ℕ) (u : Pos m) : ℝ :=
  if p ≤ u.2.val ∧ next u p = a then 1 else 0

omit F hN in
def base (m : ι → ℕ) (N : ℕ) (a : Option ι) (p : ℕ) : ℝ :=
  a.elim (nZero m N p) (fun i => remSteps m i p)

omit F hN [Fintype ι] in
lemma visit_none (p : ℕ) (u : Pos m) :
    visit none p u = if p < u.2.val then 1 else 0 := by
  rcases lt_trichotomy p u.2.val with h|h|h
  · simp [visit,next,h.ne,h,h.le]
  · simp [visit,next,h]
  · simp [visit,next,not_lt.mpr h.le,not_le.mpr h]

omit F hN [Fintype ι] in
lemma visit_some (i : ι) (p : ℕ) (u : Pos m) :
    visit (some i) p u = if u.1 = i ∧ u.2.val = p then 1 else 0 := by
  by_cases h : p = u.2.val
  · simp [visit,next,h]
  · simp [visit,next,h,Ne.symm h]


theorem prefix_some (i : ι) (p : ℕ) :
    F.G (some i :: zeros p) (some i :: zeros p) =
      remSteps m i p • F.e + ∑ u : Pos m, visit (some i) p u • Q F hN u u := by
  by_cases h : p ≤ m i
  · let u : Pos m := ⟨i,⟨p,by omega⟩⟩
    have hw : some i :: zeros p = marked u (suffix u) := by
      simp [marked,u,zeros]
    have hu : visit (some i) p u = 1 := by rw [visit_some]; simp [u]
    have hsum : (∑ v : Pos m, visit (some i) p v • Q F hN v v) = Q F hN u u := by
      rw [sum_eq_single u,hu,one_smul]
      · rintro ⟨j,k⟩ _ hne
        have hx : ¬j = i ∨ ¬k.val = p := by
          by_contra! ht
          obtain ⟨rfl,rfl⟩ := ht
          exact hne rfl
        rw [visit_some,if_neg (by simpa only [not_and_or] using hx),zero_smul]
      · simp
    rw [hw,hsum,marked_eq F hN u u _ le_rfl le_rfl,if_pos rfl]
    rfl
  · have hw : 1 < ScalarTrace.cost (labelCost m N) (some i :: zeros p) := by
      rw [past_iff hN,mass_cons,weight,zeros,mass_zero]
      have := hN i
      omega
    have hv (v : Pos m) : visit (some i) p v = 0 := by
      rw [visit_some,if_neg]
      rintro ⟨hi,hv⟩
      have h' := bound v
      rw [hv,hi] at h'
      exact h h'
    simp [F.G_past_left hw,remSteps,show m i-p = 0 by omega,hv]


omit F hN in
lemma visit_sum {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : ℕ) (u : Pos m) (f : Option ι → M) :
    (∑ a, visit a p u • f a) = if p ≤ u.2.val then f (next u p) else 0 := by
  by_cases hp : p ≤ u.2.val <;> simp [visit,hp,ite_smul]

omit F hN [DecidableEq ι] in
lemma base_step (m : ι → ℕ) (N p : ℕ) :
    nZero m N p = 1 + ∑ a, base m N a (p+1) := by
  rw [Fintype.sum_option]
  simp only [base,Option.elim]
  linarith only [nZero_step m N p]

theorem prefix_none (p : ℕ) (hp : p ≤ N) :
    F.G (none :: zeros p) (none :: zeros p) =
      nZero m N p • F.e + ∑ u : Pos m, visit none p u • Q F hN u u := by
  induction hp using Nat.decreasingInduction with
  | self =>
    have hz (i : ι) : remSteps m i N = 0 := by
      have := hN i
      simp [remSteps,show m i - N = 0 by omega]
    have hv (u : Pos m) : visit none N u = 0 := by
      have := bound u
      have := hN u.1
      rw [visit_none,if_neg (by omega)]
    simp [more_zero F hN,nZero,hz,hv,tri]
  | of_succ p hp ih =>
    have hl : ScalarTrace.cost (labelCost m N) (none :: zeros p) < 1 := by
      rw [lower_iff hN,mass_cons,zeros,mass_zero,weight]; omega
    have hs (a : Option ι) : F.G (a :: zeros (p+1)) (a :: zeros (p+1)) =
        base m N a (p+1) • F.e + ∑ u : Pos m, visit a (p+1) u • Q F hN u u := by
      cases a with
      | none => exact ih
      | some i => exact prefix_some F hN i (p+1)
    rw [F.G_lower _ _ hl,if_pos rfl,← zeros_succ]
    simp only [hs,sum_add_distrib,← Finset.sum_smul]
    rw [← add_assoc,base_step,add_smul,one_smul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [visit_sum (p+1) u (fun _ => Q F hN u u),visit_none]
    simp only [Nat.succ_le_iff,ite_smul,one_smul,zero_smul]

theorem prefix_eq (a : Option ι) (p : ℕ) (hp : p ≤ N) :
    F.G (a :: zeros p) (a :: zeros p) =
      base m N a p • F.e + ∑ u : Pos m, visit a p u • Q F hN u u := by
  cases a with
  | none => exact prefix_none F hN p hp
  | some i => exact prefix_some F hN i p

end SynchronousBinary.Tsirelson.Word.Level
