import SynchronousBinary.Tsirelson.AppendixBInertia
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! B.1. Each checked integer step gives an exact identity of real
quadratic forms. The count of each sign controls a linear system
annihilating precisely the pivots of that sign. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Inertia
set_option maxHeartbeats 1000000

def State.update (z : State) (x y : ℝ) : ℝ :=
  (z.d * x^2 + 2 * z.e * x*y + z.n * y^2) / z.c

def State.row (z : State) (x y w : ℝ) : ℝ :=
  z.d*x + z.e*y + z.c*second*w

def State.gain (z : State) (x y w : ℝ) : ℝ :=
  (z.row x y w)^2 / ((z.c : ℝ)*z.d)

theorem State.eliminate (a σ : ℤ) (i : ℕ) (z : State) (hz : z.good) (x y w : ℝ) :
    z.update x y + 2 * second * x*w + 2 * first σ (i+1) * y*w + diag a σ (i+2) * w^2 =
    z.gain x y w + (step a σ i z).update y w := by
  obtain ⟨hc,hd,he⟩ := hz
  have hc' : (z.c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hd' : (z.d : ℝ) ≠ 0 := by exact_mod_cast hd
  have he' : ((step a σ i z).d : ℝ)*z.c = (z.d : ℝ)*z.n - z.e*z.e := by
    exact_mod_cast he
  unfold update gain row
  simp only [step,Int.cast_sub,Int.cast_mul] at he' ⊢
  field_simp
  linear_combination -y^2 * he'

abbrev Seq := ℤ → ℝ

def window (x : Seq) (i : ℕ) := x (i - 48 : ℤ)

def charge (a σ : ℤ) (x : Seq) (i : ℕ) : ℝ :=
  let u := window x
  (diag a σ i : ℝ) * u i ^ 2 + 2 * first σ i * u i * u (i+1) +
    2 * second * u i * u (i+2)

def balance (a σ : ℤ) (x : Seq) (i : ℕ) : ℝ :=
  let u := window x
  (state a σ i).update (u i) (u (i+1)) -
    ((diag a σ i : ℝ) * u i ^ 2 + 2 * first σ i * u i * u (i+1) +
      (diag a σ (i+1) : ℝ) * u (i+1)^2)

def gain (a σ : ℤ) (x : Seq) (i : ℕ) : ℝ :=
  (state a σ i).gain (window x i) (window x (i+1)) (window x (i+2))

def energy (a σ : ℤ) (x : Seq) : ℝ := ∑ i ∈ Finset.range 96, charge a σ x i

theorem Certified.sum_gain {a σ : ℤ} {k : ℕ} (h : Certified a σ k)
    (x : Seq) (hx : x 48 = 0) (hy : x 49 = 0) :
    energy a σ x = ∑ i ∈ Finset.range 96, gain a σ x i := by
  have step' (i : ℕ) (hi : i ∈ Finset.range 96) :
      charge a σ x i - gain a σ x i =
      balance a σ x (i+1) - balance a σ x i := by
    have hh := State.eliminate a σ i _ (h.1 ⟨i,Finset.mem_range.mp hi⟩)
      (window x i) (window x (i+1)) (window x (i+2))
    simp only [charge,gain,balance,state] at hh ⊢
    linarith only [hh]
  have he := Finset.sum_congr rfl step'
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib] at he
  have h0 : balance a σ x 0 = 0 := by simp [balance,state,State.update]
  have h96 : balance a σ x 96 = 0 := by
    have hx' : window x 96 = 0 := hx
    have hy' : window x (96+1) = 0 := hy
    simp only [balance,hx',hy',State.update]
    ring
  rw [h0,h96,sub_self,sub_eq_zero] at he
  exact he

/-- The endpoint indexed by +1 needs a nonnegative subspace, the endpoint
indexed by -1 a nonpositive one. Select the opposite pivots in each case. -/
def selected (a σ : ℤ) : Finset ℕ :=
  (Finset.range 96).filter fun i =>
    if σ = 1 then (state a σ i).negative else ¬ (state a σ i).negative

theorem Certified.right_card {a : ℤ} {k : ℕ} (h : Certified a 1 k) :
    (selected a 1).card = k := by
  have he := h.2
  rw [Finset.sum_boole,Nat.cast_id] at he
  simpa [selected] using he

theorem Certified.left_card {a : ℤ} {k : ℕ} (h : Certified a (-1) k) :
    (selected a (-1)).card + k = 96 := by
  have he := Finset.card_filter_add_card_filter_not (s := Finset.range 96)
    (fun i => (state a (-1) i).negative)
  have hc := h.2
  rw [Finset.sum_boole,Nat.cast_id] at hc
  rw [hc,Finset.card_range] at he
  simpa [selected,Nat.add_comm] using he

def constraints (a σ : ℤ) : Seq →ₗ[ℝ] (↥(selected a σ) → ℝ) where
  toFun x j := (state a σ j.val).row (window x j.val)
    (window x (j.val+1)) (window x (j.val+2))
  map_add' x y := by funext j; simp only [State.row,window,Pi.add_apply]; ring
  map_smul' r x := by funext j; simp only [State.row,window,Pi.smul_apply,smul_eq_mul,
    RingHom.id_apply]; ring

theorem Certified.row_signed {a σ : ℤ} {k : ℕ} (h : Certified a σ k) (hs : σ=1 ∨ σ= -1)
    (x : Seq) (hz : constraints a σ x = 0)
  (i : ℕ) (hi : i ∈ Finset.range 96) :
    0 ≤ (σ:ℝ)*gain a σ x i := by
  let z := state a σ i
  by_cases hsel : i ∈ selected a σ
  · have hw : z.row (window x i) (window x (i+1)) (window x (i+2)) = 0 :=
      congrFun hz ⟨i,hsel⟩
    unfold gain State.gain
    simp only [show state a σ i = z from rfl,hw,zero_pow (by decide : 2 ≠ 0),zero_div,
      mul_zero,le_refl]
  · rw [selected,Finset.mem_filter] at hsel
    have h' := fun hp => hsel ⟨hi,hp⟩
    unfold gain State.gain
    rcases hs with rfl|rfl
    · have hn : 0 ≤ ((state a 1 i).c : ℝ) * (state a 1 i).d := by
        have hn' : 0 ≤ (state a 1 i).c * (state a 1 i).d := by
          simpa [State.negative] using h'
        exact_mod_cast hn'
      rw [Int.cast_one,one_mul]
      exact div_nonneg (sq_nonneg _) hn
    · have hn : ((state a (-1) i).c : ℝ) * (state a (-1) i).d < 0 := by
        have hn' : (state a (-1) i).c * (state a (-1) i).d < 0 := by
          simpa [State.negative] using h'
        exact_mod_cast hn'
      rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_nonneg]
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le

theorem Certified.signed {a σ : ℤ} {k : ℕ} (h : Certified a σ k) (hs : σ=1 ∨ σ= -1)
    (x : Seq) (hx : x 48 = 0) (hy : x 49 = 0) (hz : constraints a σ x = 0) :
    0 ≤ (σ : ℝ) * energy a σ x := by
  rw [h.sum_gain x hx hy, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro i hi
  exact h.row_signed hs x hz i hi

end SynchronousBinary.Tsirelson.AppendixB.Inertia
