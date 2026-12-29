import SynchronousBinary.Tsirelson.AppendixATransfer

/-! Cyclic trace formulas for differentials in the path basis. -/
noncomputable section
set_option maxHeartbeats 700000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def DMat (F : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ) :=
  ∀ i j, HasDerivAt (fun t => F t i j) (D i j) 0

variable {F G : ℝ → Matrix ι ι ℝ} {D E : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem DMat.mul (h : DMat F D) (g : DMat G E) :
    DMat (fun t => F t * G t) (D * G 0 + F 0 * E) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (h i k).mul (g k j)

omit [DecidableEq ι] in
theorem DMat.trace (h : DMat F D) : HasDerivAt (fun t => (F t).trace) D.trace 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ => h i i

theorem DMat.pow (h : DMat F D) (k : ℕ) :
    ∃ E, DMat (fun t => F t ^ (k+1)) E ∧ ∀ j : ℕ,
      Matrix.trace (F 0 ^ j * E) =
        (k+1:ℝ) * Matrix.trace (F 0 ^ (j+k) * D) := by
  induction k with
  | zero => refine ⟨D,by simpa using h,fun j => by simp⟩
  | succ k ih =>
    obtain ⟨E,hE,htr⟩ := ih
    refine ⟨E * F 0 + F 0 ^ (k+1) * D, ?_, ?_⟩
    · simp only [pow_succ _ (k+1)]; exact hE.mul h
    · intro j
      rw [Matrix.mul_add, trace_add, trace_mul_cycle', ← Matrix.mul_assoc, ← pow_succ',
        htr, ← Matrix.mul_assoc, ← pow_add, show j+1+k = j+(k+1) by omega, Nat.cast_succ]
      ring

theorem DMat.trace_pow (h : DMat F D) (k : ℕ) :
    HasDerivAt (fun t => (F t ^ (k+1)).trace)
      ((k+1:ℝ) * Matrix.trace (F 0 ^ k * D)) 0 := by
  obtain ⟨E,hE,htr⟩ := h.pow k
  have he := htr 0
  rw [pow_zero, one_mul, zero_add] at he
  rw [← he]
  exact hE.trace

def tangent (idx : ι → ℕ) (d : ℝ) (p : P) (l : Site) : Matrix ι ι ℝ :=
  Matrix.of fun i j => deriv (fun t => fieldK idx d (axis p l t) i j) 0

def momentJac (idx : ι → ℕ) (d : ℝ) (p : P) (l : Site) (k : ℕ) : ℝ :=
  deriv (fun t => fieldMoment idx d (axis p l t) k) 0

theorem tangent_deriv (idx : ι → ℕ) {d : ℝ} {p : P} (hd : d ≠ 0) (hr : Regular d p)
    (l : Site) : DMat (fun t => fieldK idx d (axis p l t)) (tangent idx d p l) := by
  intro i j
  have h := first_axis_K idx (a := 0) (q := fun _ => p) (RatF.const d) hd
    (fun _ => RatF.const _) hr l
  exact (at_point (h i j).diff).hasDerivAt

theorem momentJac_eq (idx : ι → ℕ) {d : ℝ} {p : P} (hd : d ≠ 0) (hr : Regular d p)
    (l : Site) (k : ℕ) :
    momentJac idx d p l k = (k+1:ℝ) *
      Matrix.trace (fieldK idx d p ^ k * tangent idx d p l) := by
  have h := ((tangent_deriv idx hd hr l).trace_pow k).deriv
  rw [axis_zero] at h
  exact h

theorem testJac_eq (d e : ℝ) (i j : Site) :
    testJac d e i j = momentJac (Fin.val : Site → ℕ) d (test d e) i j.val := rfl

theorem tangent_nine (d : ℝ) (p : P) (i j : Site) :
    tangent (Fin.val : Site → ℕ) d p 9 i j = if i = 9 ∧ j = 9 then 1 else 0 := by
  have hk (t : ℝ) :
      fieldK (Fin.val : Site → ℕ) d (axis p 9 t) i j =
      fieldK (Fin.val : Site → ℕ) d p i j + if i = 9 ∧ j = 9 then t else 0 := by
    have hx : realX d (axis p 9 t) = realX d p := by funext i; simp [realX,realB,axis]
    have hy : realY d (axis p 9 t) = realY d p := by funext i; simp [realY,hx,realB,axis]
    have hh : fieldH (Fin.val : Site → ℕ) d (axis p 9 t) = fieldH Fin.val d p := by
      simp [fieldH,hx,axis]
    have hg : fieldG (Fin.val : Site → ℕ) d (axis p 9 t) = fieldG Fin.val d p := by
      simp [fieldG,hy,axis]
    simp only [fieldK,hh,hg,hx,Matrix.of_apply]
    simp [axis, show i.val = 9 ↔ i = 9 from ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩]
    split_ifs <;> first | ring1 | grind
  simp only [tangent, Matrix.of_apply, hk]
  split
  · simp
  · simp

end SynchronousBinary.Tsirelson.AppendixA
