import SynchronousBinary.Tsirelson.WordRankReal

/-! A finite rank certificate for dimension transfer. In the rational chain
basis take b = 1/5 and w₃+w₄ = 9b−1−w₂. Two successive returning entries
vanish, at cuts 8|9 and 9|10. For this reason first derivatives seen by the
initial nine sites depend only on the ten-site window. Two auxiliary rows
account for a common translation and the intervening singleton. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix
abbrev R := ZMod 10201
abbrev Site := Fin 10
abbrev M := Matrix Site Site R
abbrev Params := Fin 10 → R

def jacMod : Matrix Site Site (ZMod 101) :=
  !![6,25,38,62,20,74,63,46,24,31;
     57,18,17,52,33,95,28,77,59,9;
     32,19,60,95,21,41,54,59,62,28;
     16,20,68,59,25,79,53,77,73,92;
     2,84,10,75,68,33,43,21,44,57;
     2,41,79,61,65,43,78,79,84,72;
     0,76,58,84,98,9,23,35,38,53;
     85,28,36,63,98,17,83,41,28,90;
     10,20,5,50,4,86,28,78,36,8;
     1,29,50,24,31,95,50,35,47,39]

private def jacInv : Matrix Site Site (ZMod 101) :=
  !![93,83,10,68,39,18,68,8,4,45;
     30,19,98,76,1,57,67,52,17,82;
     70,0,20,59,84,90,14,78,51,2;
     84,95,34,81,59,26,59,9,27,87;
     36,25,50,61,68,66,30,90,63,62;
     50,10,80,6,95,72,99,6,6,14;
     72,99,36,86,49,10,48,37,8,73;
     26,62,36,13,97,27,89,38,51,52;
     10,65,73,34,13,72,49,70,47,97;
     53,63,49,59,74,5,14,93,5,10]

def sum10 {S : Type} [Add S] (f : Site → S) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9))))))))

theorem sum10_eq {S : Type} [AddCommMonoid S] (f : Site → S) :
    sum10 f = ∑ i, f i := by
  simp only [sum10, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem jacMod_nonsingular : jacMod.det ≠ 0 := by
  have h : jacMod * jacInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← sum10_eq]
    fin_cases i <;> fin_cases j <;> decide +kernel
  have h' := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h'
  intro hz
  rw [hz, zero_mul] at h'
  exact (by decide +kernel : (0:ZMod 101) ≠ 1) h'

def mul10 (X Y : M) : M := Matrix.of fun i j => sum10 fun l => X i l * Y l j

theorem mul10_eq (X Y : M) : mul10 X Y = X * Y := by
  ext i j
  rw [mul10, Matrix.of_apply, Matrix.mul_apply, sum10_eq]

def pow10 (X : M) : ℕ → M
  | 0 => X
  | k+1 => mul10 (pow10 X k) X

theorem pow10_eq (X : M) (k : ℕ) : pow10 X k = X^(k+1) := by
  induction k with
  | zero => rw [pow10, pow_one]
  | succ k ih => rw [pow10, mul10_eq, ih, ← pow_succ]

def trace10 (X : M) := sum10 fun i => X i i
theorem trace10_eq (X : M) : trace10 X = X.trace := sum10_eq _

def point : Params := ![5102,5100,2040,1,2,3,4,1,0,0]
def shift (l : Fin 10) : Params := fun i => point i + if l = i then 101 else 0

def b (p : Params) : R := (1 + p 0 + p 1 - p 2) * 7419
def x (p : Params) (i : Site) : R :=
  if i.val % 2 = 0 then 1 + p 0 - i.val * b p else (i.val+1:R) * b p - 1 - p 0
def y (p : Params) (i : Site) : R := b p - x p i

def pair (r s : R) (w : Site → R) (parity : ℕ) : M :=
  let d := fun i => (r*r-s*s) * (w i)⁻¹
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
    p 5 * H i j + p 6 * G i j + p 7 * (mul10 H G i j + mul10 G H i j) +
      if i = j then p 3 * x p i * x p i + p 4 * x p i + p 8 +
        (if i.val = 9 then p 9 else 0) else 0

def moment (p : Params) (l : Fin 10) := trace10 (pow10 (raw p) l.val)

theorem moment_eq (p : Params) (l : Fin 10) :
    moment p l = ((raw p)^(l.val+1)).trace := by
  rw [moment, trace10_eq, pow10_eq]

theorem eleven_unit : (11:R) * 7419 = 1 := by decide +kernel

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

theorem finite_differences (i j : Fin 10) :
    moment (shift i) j - moment point j =
      101 * ((jacMod i j).val : R) := by
  have he :
      List.ofFn (fun l => moment (shift i) l - moment point l) =
      List.ofFn (fun l => 101 * ((jacMod i l).val : R)) := by
    fin_cases i <;> decide +kernel
  exact congrFun (List.ofFn_injective he) j

end SynchronousBinary.Tsirelson.AppendixA
