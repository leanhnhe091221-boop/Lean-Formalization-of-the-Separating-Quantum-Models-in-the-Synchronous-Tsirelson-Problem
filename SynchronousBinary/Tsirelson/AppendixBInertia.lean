import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin

/-! B.1. Fraction-free symmetric elimination of the two pentadiagonal
endpoint matrices. Site zero of the finite matrix is site -48 of (14.2).
The four boundary columns of W contribute 89/64, 25/64, 25/64, 89/64
to the diagonal of WWᵀ, and -5/8 on its two outer edges. All entries
are multiplied by the common positive factor 9·10¹⁵. -/
namespace SynchronousBinary.Tsirelson.AppendixB
namespace Inertia
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def scale : ℤ := 9 * 10^15

def diagCorrection (i : ℕ) : ℤ :=
  if i = 0 ∨ i = 95 then 89 else if i = 1 ∨ i = 94 then 25 else 0

def diag (a σ : ℤ) (i : ℕ) : ℤ :=
  scale / 2 + (if i % 2 = 0 then 48 - (i : ℤ) else (i : ℤ) - 48) * scale -
  9*a - σ * (scale/20 + diagCorrection i * (scale/2304))

def first (σ : ℤ) (i : ℕ) : ℤ :=
  (if i % 2 = 0 then scale*5/2 else scale) +
  (if i = 0 ∨ i = 94 then σ * (scale*5/288) else 0)

def second : ℤ := -(scale*5/8)

/-- The Schur complement at the current step differs from the original
matrix only in its leading two-by-two block, now (d,e;e,n) / c. -/
structure State where
  c : ℤ
  d : ℤ
  e : ℤ
  n : ℤ

def step (a σ : ℤ) (i : ℕ) (z : State) : State :=
  ⟨z.d, (z.d*z.n - z.e*z.e) / z.c, z.d*first σ (i+1) - z.e*second,
    z.d*diag a σ (i+2) - z.c*second*second⟩

def state (a σ : ℤ) : ℕ → State
  | 0 => ⟨1,diag a σ 0,first σ 0,diag a σ 1⟩
  | i+1 => step a σ i (state a σ i)

def State.good (z : State) : Prop :=
  z.c ≠ 0 ∧ z.d ≠ 0 ∧ ((z.d*z.n - z.e*z.e) / z.c) * z.c = z.d*z.n - z.e*z.e

instance (z : State) : Decidable z.good := by unfold State.good; infer_instance

def State.negative (z : State) : Prop := z.c*z.d < 0

instance (z : State) : Decidable z.negative := by unfold State.negative; infer_instance

def Certified (a σ : ℤ) (k : ℕ) : Prop :=
  (∀ i : Fin 96, (state a σ i.val).good) ∧
  (∑ i ∈ Finset.range 96, if (state a σ i).negative then 1 else 0) = k

instance (a σ : ℤ) (k : ℕ) : Decidable (Certified a σ k) := by
  unfold Certified
  infer_instance

theorem left0 : Certified (-3744173026696347) (-1) 44 := by decide +kernel
theorem right0 : Certified (-3744173026696347) 1 45 := by decide +kernel
theorem left1 : Certified (-2880215299203793) (-1) 45 := by decide +kernel
theorem right1 : Certified (-2880215299203793) 1 46 := by decide +kernel
theorem left2 : Certified (-1697559107601476) (-1) 46 := by decide +kernel
theorem right2 : Certified (-1697559107601476) 1 47 := by decide +kernel
theorem left3 : Certified 4022491213863397 (-1) 49 := by decide +kernel
theorem right3 : Certified 4022491213863397 1 50 := by decide +kernel

end Inertia
end SynchronousBinary.Tsirelson.AppendixB
