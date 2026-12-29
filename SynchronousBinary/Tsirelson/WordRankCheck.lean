import SynchronousBinary.Tsirelson.WordRank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn

/-! Finite differences for the nine-site field of Appendix A.1.
Computation takes place in ℤ/101²ℤ. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace SynchronousBinary.Tsirelson.Word.RankCheck
open Matrix

abbrev R := ZMod 10201
abbrev Site := Fin 9
abbrev M := Matrix Site Site R
abbrev Params := Fin 8 → R

def sum9 (f : Site → R) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))))

theorem sum9_eq (f : Site → R) : sum9 f = ∑ i, f i := by
  simp only [sum9, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

def mul9 (X Y : M) : M := Matrix.of fun i j => sum9 fun l => X i l * Y l j

theorem mul9_eq (X Y : M) : mul9 X Y = X * Y := by
  ext i j
  rw [mul9, Matrix.of_apply, Matrix.mul_apply, sum9_eq]

def pow9 (X : M) : ℕ → M
  | 0 => X
  | k+1 => mul9 (pow9 X k) X

theorem pow9_eq (X : M) (k : ℕ) : pow9 X k = X^(k+1) := by
  induction k with
  | zero => rw [pow9, pow_one]
  | succ k ih => rw [pow9, mul9_eq, ih, ← pow_succ]

def trace9 (X : M) := sum9 fun i => X i i
theorem trace9_eq (X : M) : trace9 X = X.trace := sum9_eq _

def point : Params := ![2,3,4,1,2,3,4,1]
def shift (l : Fin 8) : Params := fun i => point i + if l = i then 101 else 0

def b (p : Params) : R := (1 + p 0 + p 1 - p 2) * 2267
def x (p : Params) (i : Site) : R :=
  if i.val % 2 = 0 then 1 + p 0 - i.val * b p else (i.val+1:R) * b p - 1 - p 0
def y (p : Params) (i : Site) : R := b p - x p i

def pair (r s : R) (w : Site → R) (parity : ℕ) : M :=
  let d := fun i => (r*r - s*s) * (w i)⁻¹
  Matrix.of fun i j =>
    if i = j then d i
    else if i.val % 2 = parity ∧ j.val = i.val + 1 then 1
    else if j.val % 2 = parity ∧ i.val = j.val + 1 then
      2*(r*r+s*s) - w j * w j - d j * d j
    else 0

def raw (p : Params) : M :=
  let H := pair 1 (p 0) (x p) 1
  let G := pair (p 1) (p 2) (y p) 0
  Matrix.of fun i j =>
    p 5 * H i j + p 6 * G i j + p 7 * (mul9 H G i j + mul9 G H i j) +
      if i = j then p 3 * x p i * x p i + p 4 * x p i else 0

def centered (p : Params) : M :=
  Matrix.of fun i j => raw p i j - if i = j then trace9 (raw p) * 2267 else 0

def moment (p : Params) (l : Fin 8) : R := trace9 (pow9 (centered p) (l.val+1))

theorem moment_eq (p : Params) (l : Fin 8) :
    moment p l = ((centered p)^(l.val+2)).trace := by
  rw [moment, trace9_eq, pow9_eq]


/-- 2267 is the exact modular inverse of the dimension. -/
theorem nine_unit : (9:R) * 2267 = 1 := by decide +kernel

def denominators (p : Params) : Site → R × R :=
  fun j => (x p j * (x p j)⁻¹, y p j * (y p j)⁻¹)

theorem denominator_units (j : Site) :
    denominators point j = (1,1) ∧ ∀ i, denominators (shift i) j = (1,1) := by
  have h : List.ofFn (denominators point) = List.ofFn (fun _ : Site => ((1,1) : R × R)) := by
    decide +kernel
  refine ⟨congrFun (List.ofFn_injective h) j,fun i => ?_⟩
  have hs : List.ofFn (denominators (shift i)) =
      List.ofFn (fun _ : Site => ((1,1) : R × R)) := by
    fin_cases i <;> decide +kernel
  exact congrFun (List.ofFn_injective hs) j

/-- The 64 differences are equal to 101 times the displayed residues,
in the ring modulo 101². This checks divisibility as well as the quotient. -/
theorem finite_differences (i j : Fin 8) :
    moment (shift i) j - moment point j =
      101 * ((momentJacobian i j).val : R) := by
  have he :
      List.ofFn (fun l => moment (shift i) l - moment point l) =
      List.ofFn (fun l => 101 * ((momentJacobian i l).val : R)) := by
    fin_cases i <;> decide +kernel
  exact congrFun (List.ofFn_injective he) j

def differenceMatrix : Matrix (Fin 8) (Fin 8) (ZMod 101) :=
  Matrix.of fun i j => (((moment (shift i) j - moment point j).val / 101 : ℕ) : ZMod 101)

theorem difference_matrix_eq : differenceMatrix = momentJacobian := by
  ext i j
  rw [differenceMatrix, Matrix.of_apply, finite_differences]
  have hm : (momentJacobian i j).val < 101 := (momentJacobian i j).val_lt
  rw [show (101:R) = ((101:ℕ):R) by decide +kernel, ← Nat.cast_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]

theorem difference_det : differenceMatrix.det = 4 := difference_matrix_eq ▸ jacobian_det

end SynchronousBinary.Tsirelson.Word.RankCheck
