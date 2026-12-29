import SynchronousBinary.Tsirelson.AppendixBBox
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! B.3, the finite five-dimensional sign test in the alternating-edge
coordinates. The input is the six central entries after enlargement in B.2
and five ordered roots. An independent certificate is required to prove
that the particular infinite-window coefficients and roots lie in these
boxes. The polarization below is evaluated on the indicated real inputs,
with integer enclosures propagated by the proofs in AppendixBBox. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
open Val
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

/-- Strict upper triangle of the symmetric central matrix, in row order.
Centers rounded to 23 decimals. Allow 10⁻²⁰ plus a rounding unit. -/
def centralMid (i : Fin 6) : ℤ :=
  ![52660287946695616271685,26699152667944365616122,43522692748352245503375,
    47514682348351893788147,35271164454664803422914,21858702865574619873771] i * 10^9

def centralRadius : ℕ := 1001 * 10^9

/-- B.3 isolates each eigenvalue within 10⁻¹² of the stated center. -/
def rootMid (i : Fin 5) : ℤ :=
  ![-324967181241,-209358130259,-15547512438,211403547310,338469276628] i * 10^20

def rootRadius : ℕ := 10^20

structure Inputs where
  c : Fin 6 → ℝ
  t : Fin 5 → ℝ
  hc : ∀ i, |c i * scale - centralMid i| ≤ (centralRadius : ℝ)
  ht : ∀ i, |t i * scale - rootMid i| ≤ (rootRadius : ℝ)

def Inputs.coeff (u : Inputs) (i : Fin 6) : Val :=
  ⟨u.c i, centralMid i, centralRadius, u.hc i⟩

def Inputs.ev (u : Inputs) (i : Fin 5) : Val :=
  ⟨u.t i, rootMid i, rootRadius, u.ht i⟩

private def nominal : Inputs where
  c i := (Val.center (centralMid i) centralRadius).real
  t i := (Val.center (rootMid i) rootRadius).real
  hc i := (Val.center (centralMid i) centralRadius).bound
  ht i := (Val.center (rootMid i) rootRadius).bound

theorem roots_separated : ∀ i j : Fin 5, i ≠ j →
    rootRadius + rootRadius < (rootMid i - rootMid j).natAbs := by decide +kernel

/-- A single enclosure valid simultaneously for every admissible input.
The numerical midpoint and radius belong to the closed field `box`. -/
structure Family where
  box : Val
  eval : Inputs → ℝ
  bound : ∀ u, |eval u * scale - box.mid| ≤ (box.rad : ℝ)

def Family.point (f : Family) (u : Inputs) : Val :=
  ⟨f.eval u, f.box.mid, f.box.rad, f.bound u⟩

def Family.const (x : Val) : Family := ⟨x, fun _ => x.real, fun _ => x.bound⟩

instance : Zero Family := ⟨Family.const 0⟩
instance : One Family := ⟨Family.const 1⟩
instance : Add Family := ⟨fun x y =>
  ⟨x.box + y.box,fun u => x.eval u + y.eval u,fun u => (x.point u + y.point u).bound⟩⟩
instance : Sub Family := ⟨fun x y =>
  ⟨x.box - y.box,fun u => x.eval u - y.eval u,fun u => (x.point u - y.point u).bound⟩⟩
instance : Neg Family := ⟨fun x =>
  ⟨-x.box,fun u => -x.eval u,fun u => (-(x.point u)).bound⟩⟩
instance : Mul Family := ⟨fun x y =>
  ⟨x.box * y.box,fun u => x.eval u * y.eval u,fun u => (x.point u * y.point u).bound⟩⟩

def rat (n : ℤ) (d : ℕ) (hd : 0 < d := by decide) := Family.const (frac n d hd)

def central (i : Fin 6) : Family :=
  ⟨nominal.coeff i, fun u => u.c i, fun u => u.hc i⟩

def root (i : Fin 5) : Family :=
  ⟨nominal.ev i, fun u => u.t i, fun u => u.ht i⟩

def invGap (i j : Fin 5) (h : i ≠ j) : Family :=
  ⟨recip (nominal.ev i - nominal.ev j) (roots_separated i j h),
   fun u => (u.t i - u.t j)⁻¹,
   fun u => (recip (u.ev i - u.ev j) (roots_separated i j h)).bound⟩

abbrev Mat := Fin 5 → Fin 5 → Family

def diag (d : Fin 5 → Family) : Mat := fun i j => if i = j then d i else 0

def scalar (x : Family) : Mat := diag (fun _ => x)

def times (x : Family) (A : Mat) : Mat := fun i j => x * A i j

def mul (A B : Mat) : Mat := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j

def tr (A : Mat) : Family := A 0 0 + A 1 1 + A 2 2 + A 3 3 + A 4 4

def bracket (A B : Mat) : Mat := mul A B - mul B A

def two := rat 2 1

def D := diag ![rat 2 1,rat (-2) 5,rat 2 5,rat 6 5,rat (-6) 5]

def T : Mat := ![
  ![0,0,0,0,0], ![0,0,1,0,0], ![0,rat 96 25,0,0,0],
  ![0,0,0,0,1], ![0,0,0,rat 64 25,0]]

def R : Mat := ![
  ![0,1,0,0,0], ![rat 64 25,0,0,0,0], ![0,0,0,1,0],
  ![0,0,rat 96 25,0,0], ![0,0,0,0,0]]

def c0 := (central 1 + central 2 + central 3 + central 4) * rat 1 4
def p := (central 1 + central 2 - central 3 - central 4) * rat 1 4
def q := (central 1 - central 2 + central 3 - central 4) * rat 1 4
def h := (central 1 - central 2 - central 3 + central 4) * rat 1 4
def lam := central 0 - c0
def nu := central 5 - c0
def V := times p T + times q R

/-- The traceless multiplier (13.4) in the fixed diagonal similarity of B.3. -/
def multiplier : Mat :=
  let K₀ := times lam D - times ((lam + nu) * rat 5 8) (mul D D) +
    V - times (h * rat 5 8) (mul T R + mul R T)
  K₀ - scalar (tr K₀ * rat 1 5)

def K (u : Inputs) (i j : Fin 5) : Val := (multiplier i j).point u

/-- Spectral interpolation factors, with the skipped index represented by I. -/
def factor (i j : Fin 5) : Mat :=
  if hij : i = j then scalar 1 else
    times (invGap i j hij) (multiplier - scalar (root j))

def E (k : Fin 5) : Mat :=
  let i := (![0,2,1,4,3] : Fin 5 → Fin 5) k
  let A := factor i
  mul (mul (A 0) (A 1)) (mul (mul (A 2) (A 3)) (A 4))

/-- Reciprocal differences 1/(xⱼ−xᵢ), with zero on the diagonal. -/
def gap : Mat := ![
  ![0, rat (-5) 12, rat (-5) 8, rat (-5) 4, rat (-5) 16],
  ![rat 5 12, 0, rat 5 4, rat 5 8, rat (-5) 4],
  ![rat 5 8, rat (-5) 4, 0, rat 5 4, rat (-5) 8],
  ![rat 5 4, rat (-5) 8, rat (-5) 4, 0, rat (-5) 12],
  ![rat 5 16, rat 5 4, rat 5 8, rat 5 12, 0]]

def derivativeT (P : Mat) : Mat :=
  let a := rat 10 96 * P 1 1
  let b := rat (-30) 64 * P 3 3
  ![![0,0,0,0,0], ![0,0,a,0,0], ![0,a*T 2 1,0,0,0],
    ![0,0,0,0,b], ![0,0,0,b*T 4 3,0]]

def derivativeR (Q : Mat) : Mat :=
  let a := rat 30 64 * Q 0 0
  let b := rat (-10) 96 * Q 2 2
  ![![0,a,0,0,0], ![a*R 1 0,0,0,0,0], ![0,0,0,b,0],
    ![0,0,b*R 3 2,0,0], ![0,0,0,0,0]]

def second (X : Mat) : Family :=
  let a := X 0 0
  let b := a + X 1 1
  let c := b + X 2 2
  let d := c + X 3 3
  let P := diag ![0,b,-b,d,-d]
  let Q := diag ![a,-a,c,-c,0]
  let J : Mat := fun i j => gap i j * X i j
  let Tp := derivativeT P
  let Rp := derivativeR Q
  let JT := bracket J T
  let Z := bracket J (bracket J D + times two P)
  lam * tr (mul P P) + nu * tr (mul Q Q) +
    two * tr (mul (times p (Tp + JT) + times q Rp) X) +
    tr (mul (V - multiplier) Z) +
    h * (tr (mul (bracket J JT) R) + two * tr (mul (bracket J Tp) R) +
      two * tr (mul JT Rp))

def edge (i : Fin 5) : Mat := E i - E (i+1)

/-- Mixed entry of the Hessian on two disjoint edge differences. -/
def mixed (i : Fin 5) : Family :=
  let A := edge i
  let B := edge (i+2)
  (second (A+B) - second (A-B)) * rat 1 4

/-- The negatives in B.3, rounded to six decimals and expressed in scale units. -/
def printedMid (i : Fin 5) : ℤ :=
  ![82810,78617,67249,121073,101267] i * 10^26

def certificate (i : Fin 5) : Prop :=
  (printedMid i + (mixed i).box.mid).natAbs + (mixed i).box.rad < 10^26

instance instCertificate (i : Fin 5) : Decidable (certificate i) := by
  unfold certificate
  infer_instance

private theorem signs0 : certificate 0 := by decide +kernel
private theorem signs1 : certificate 1 := by decide +kernel
private theorem signs2 : certificate 2 := by decide +kernel
private theorem signs3 : certificate 3 := by decide +kernel
private theorem signs4 : certificate 4 := by decide +kernel

theorem certified_signs (i : Fin 5) : certificate i := by
  fin_cases i
  · exact signs0
  · exact signs1
  · exact signs2
  · exact signs3
  · exact signs4

theorem mixed_estimate (u : Inputs) (i : Fin 5) :
    |-(mixed i).eval u - (printedMid i : ℝ) / scale| < 1 / 10^6 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h₁ : |(printedMid i : ℝ) + (mixed i).box.mid| + (mixed i).box.rad < 10^26 := by
    have h := certified_signs i
    unfold certificate at h
    rw [← Int.cast_add,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h
  have h₂ := (mixed i).bound u
  apply lt_of_mul_lt_mul_right _ hs.le
  nth_rw 2 [← abs_of_pos hs]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hs.ne']
  have he : -(mixed i).eval u * (scale : ℝ) - printedMid i =
      -((printedMid i : ℝ) + (mixed i).box.mid) -
       ((mixed i).eval u * scale - (mixed i).box.mid) := by ring
  rw [he]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_neg, show (1 : ℝ) / 10^6 * scale = 10^26 by norm_num [scale]]
  linarith only [h₁,h₂]

/-- Each distance-two mixed entry has the strict sign in Lemma 16.1,
uniformly over both the coefficient and eigenvalue enclosures. -/
theorem mixed_negative (u : Inputs) (i : Fin 5) : (mixed i).eval u < -(67 / 1000) := by
  have hlo : 67001 * 10^26 ≤ printedMid i := by
    have h : ∀ k, 67001 * 10^26 ≤ printedMid k := by decide +kernel
    exact h i
  have hl : 67001 * 10^26 ≤ (printedMid i : ℝ) := by exact_mod_cast hlo
  have h := (abs_lt.mp (mixed_estimate u i)).1
  norm_num [scale] at h
  linarith only [h,hl]

end SynchronousBinary.Tsirelson.AppendixB
