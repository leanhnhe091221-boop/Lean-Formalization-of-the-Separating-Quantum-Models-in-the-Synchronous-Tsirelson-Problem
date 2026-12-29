import SynchronousBinary.Tsirelson.Rigid
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! The bounded alternating reflection argument in Lemma 7.1, with the
exceptional mixed and same-pair equations stated as scalar hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid

def Reflects (X E : Set ℝ) : Prop := ∀ x ∈ X, x ∈ E ∨ -x ∈ X

def BoundedAbove (X : Set ℝ) : Prop := ∃ r : ℝ, ∀ x ∈ X, x ≤ r

structure Orbit (X Y E F : Set ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  boundedX : BoundedAbove X
  boundedY : BoundedAbove Y
  paired : ∀ x, x ∈ X ↔ b-x ∈ Y
  reflectX : Reflects X E
  reflectY : Reflects Y F

variable {X Y E F : Set ℝ} {b x a : ℝ} {n : ℕ}

lemma Orbit.swap (h : Orbit X Y E F b) : Orbit Y X F E b := by
  refine ⟨h.pos,h.boundedY,h.boundedX,?_,h.reflectY,h.reflectX⟩
  intro x
  rw [h.paired,sub_sub_cancel]

lemma Orbit.stop (h : Orbit X Y E F b) (hx : x ∈ X) :
    ∃ k : ℕ, 0 < k ∧ (if k%2 = 0 then (k:ℝ)*b-x ∈ E else (k:ℝ)*b-x ∈ F) := by
  by_contra hno
  have none (k : ℕ) (hk : 0 < k) :
      ¬ (if k%2 = 0 then (k:ℝ)*b-x ∈ E else (k:ℝ)*b-x ∈ F) :=
    fun e => hno ⟨k,hk,e⟩
  have hit : ∀ k : ℕ, 0 < k →
      if k%2 = 0 then (k:ℝ)*b-x ∈ X else (k:ℝ)*b-x ∈ Y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using (h.paired x).mp hx
    | succ k hk ih =>
      have hn := none k hk
      have he : ((k+1:ℕ):ℝ)*b-x = b-(-((k:ℝ)*b-x)) := by push_cast; ring
      rw [he]
      by_cases ev : k%2 = 0
      · rw [if_pos ev] at hn ih
        rw [if_neg (by omega : (k+1)%2 ≠ 0)]
        exact (h.paired _).mp ((h.reflectX _ ih).resolve_left hn)
      · rw [if_neg ev] at hn ih
        rw [if_pos (by omega : (k+1)%2 = 0)]
        exact (h.swap.paired _).mp ((h.reflectY _ ih).resolve_left hn)
  obtain ⟨r,hr⟩ := h.boundedX
  obtain ⟨s,hs⟩ := h.boundedY
  obtain ⟨k,hk⟩ := exists_nat_gt ((max r s + x)/b)
  have hb := (div_lt_iff₀ h.pos).mp hk
  have hbig : max r s < ((k+1:ℕ):ℝ)*b-x := by push_cast; linarith [h.pos]
  have he := hit (k+1) (by omega)
  split at he
  · exact (not_lt_of_ge ((hr _ he).trans (le_max_left _ _))) hbig
  · exact (not_lt_of_ge ((hs _ he).trans (le_max_right _ _))) hbig

def NoSame (E : Set ℝ) (b : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m%2 = 0 → ∀ x ∈ E, ∀ y ∈ E, (m:ℝ)*b ≠ x+y

def Mixed (E F : Set ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m%2 = 1 → ∀ x ∈ E, ∀ y ∈ F, (m:ℝ)*b = x+y →
    m = 2*n+1 ∧ x = a

theorem Orbit.on_chain (h : Orbit X Y E F b)
    (hE : NoSame E b) (hF : NoSame F b) (hm : Mixed E F a b n)
    (hx : x ∈ X) : ∃ i : Site n, x = coord a b i := by
  obtain ⟨k,hk,he⟩ := h.stop hx
  obtain ⟨l,hl,hf⟩ := h.swap.stop ((h.paired x).mp hx)
  let m := k+l-1
  have hmpos : 0 < m := by dsimp [m]; omega
  have hcast : (m:ℝ) = k+l-1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hsum : (m:ℝ)*b = ((k:ℝ)*b-x) + ((l:ℝ)*b-(b-x)) := by rw [hcast]; ring
  by_cases ek : k%2 = 0
  · rw [if_pos ek] at he
    by_cases el : l%2 = 0
    · rw [if_pos el] at hf
      obtain ⟨hd,ha⟩ := hm m hmpos (by dsimp [m]; omega) _ he _ hf hsum
      have hi : k-1 < 2*n+1 := by dsimp [m] at hd; omega
      refine ⟨⟨k-1,hi⟩,?_⟩
      simp only [coord,if_neg (by omega : (k-1)%2 ≠ 0),Nat.cast_sub hk,Nat.cast_one]
      linarith
    · rw [if_neg el] at hf
      exact (hE m hmpos (by dsimp [m]; omega) _ he _ hf hsum).elim
  · rw [if_neg ek] at he
    by_cases el : l%2 = 0
    · rw [if_pos el] at hf
      exact (hF m hmpos (by dsimp [m]; omega) _ he _ hf hsum).elim
    · rw [if_neg el] at hf
      rw [add_comm] at hsum
      obtain ⟨hd,ha⟩ := hm m hmpos (by dsimp [m]; omega) _ hf _ he hsum
      have hi : l-1 < 2*n+1 := by dsimp [m] at hd; omega
      refine ⟨⟨l-1,hi⟩,?_⟩
      simp only [coord,if_pos (by omega : (l-1)%2 = 0),Nat.cast_sub hl,Nat.cast_one]
      linarith

def Outer : Set ℝ := {x | x = 2 ∨ x = -2}

lemma outer_sum (n : ℕ) (m : ℕ) (hm : 0 < m) {x y : ℝ} (hx : x ∈ Outer) (hy : y ∈ Outer)
    (h : (m:ℝ)*(4/size n) = x+y) : m = 2*n+1 ∧ x = 2 := by
  have hb := div_pos (show (0:ℝ) < 4 by norm_num) (size_pos n)
  have hp := mul_pos (Nat.cast_pos.mpr hm) hb
  have hd : size n * (4/size n) = 4 := mul_div_cancel₀ _ (size_pos n).ne'
  have he : x = 2 ∧ y = 2 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> constructor <;> linarith
  have hcast : (m:ℝ) = size n := mul_right_cancel₀ hb.ne' (by rw [h,hd,he.1,he.2]; norm_num)
  exact ⟨Nat.cast_injective hcast,he.1⟩

theorem Orbit.on_equal_chain (h : Orbit X Y Outer Outer (4/size n)) (hx : x ∈ X) :
    ∃ i : Site n, x = coord 2 (4/size n) i := by
  have hsame : NoSame Outer (4/size n) := by
    intro m hm hp a ha b hb he
    obtain ⟨hd,_⟩ := outer_sum n m hm ha hb he
    omega
  exact h.on_chain hsame hsame (fun m hm _ _ ha _ hb he => outer_sum n m hm ha hb he) hx

end SynchronousBinary.Tsirelson.Rigid
