import SynchronousBinary.Tsirelson.AppendixACheck

/-! The ten-site restriction of the field (9.1) in the rational path basis.
The scalar variables in positions 8 and 9 are independent auxiliary shifts
for the identity and the rank-one diagonal projection at the last site. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Word

abbrev RealM := Matrix Site Site ℝ
abbrev P := Fin 10 → ℝ

def test (d e : ℝ) : P :=
  ![3/2, (d-16)/10, (9-d)/10,e,2,3*e,4*e,e,0,0]

def axis (p : P) (l : Fin 10) (t : ℝ) : P :=
  fun j => p j + if l = j then t else 0

theorem axis_zero (p : P) (l : Fin 10) : axis p l 0 = p := by
  ext
  simp [axis]

section Field
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def realB (d : ℝ) (p : P) : ℝ := (1 + p 0 + p 1 - p 2) * d⁻¹
def realX (d : ℝ) (p : P) (i : ℕ) : ℝ :=
  if i % 2 = 0 then 1+p 0-i*realB d p else (i+1:ℝ)*realB d p - 1 - p 0
def realY (d : ℝ) (p : P) (i : ℕ) : ℝ := realB d p - realX d p i

def realPair (idx : ι → ℕ) (r s : ℝ) (w : ℕ → ℝ) (parity : ℕ) :
    Matrix ι ι ℝ :=
  let d := fun i => (r*r-s*s) * (w i)⁻¹
  Matrix.of fun i j =>
    if i = j then d (idx i)
    else if idx i % 2 = parity ∧ idx j = idx i+1 then 1
    else if idx j % 2 = parity ∧ idx i = idx j+1 then
      2*(r*r+s*s)-w (idx j)*w (idx j)-d (idx j)*d (idx j)
    else 0

def fieldH (idx : ι → ℕ) (d : ℝ) (p : P) := realPair idx 1 (p 0) (realX d p) 1
def fieldG (idx : ι → ℕ) (d : ℝ) (p : P) := realPair idx (p 1) (p 2) (realY d p) 0

def fieldK (idx : ι → ℕ) (d : ℝ) (p : P) : Matrix ι ι ℝ :=
  let H := fieldH idx d p
  let G := fieldG idx d p
  Matrix.of fun i j =>
    p 5 * H i j + p 6 * G i j + p 7 * ((H*G) i j + (G*H) i j) +
      if i = j then p 3 * realX d p (idx i) * realX d p (idx i) +
        p 4 * realX d p (idx i) + p 8 + (if idx i = 9 then p 9 else 0) else 0

def fieldMoment (idx : ι → ℕ) (d : ℝ) (p : P) (k : ℕ) : ℝ :=
  ((fieldK idx d p)^(k+1)).trace

def testJac (d e : ℝ) : Matrix Site Site ℝ :=
  Matrix.of fun i j => deriv
    (fun t => fieldMoment (Fin.val : Site → ℕ) d (axis (test d e) i t) j.val) 0

end Field

def MatJet (F : ℝ → RealM) (U V : M) : Prop :=
  ∀ i j, Jet (fun t => F t i j) (U i j) (V i j)

theorem MatJet.mul {F G : ℝ → RealM} {U V W Z : M} (hf : MatJet F U V) (hg : MatJet G W Z) :
    MatJet (fun t => F t * G t) (U * W) (V * Z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Jet.sum _ (fun k => (hf i k).mul (hg k j))

theorem MatJet.pow {F : ℝ → RealM} {U V : M} (hf : MatJet F U V) (n : ℕ) :
    MatJet (fun t => F t ^ (n+1)) (U ^ (n+1)) (V ^ (n+1)) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simp only [pow_succ _ (n+1)]
    exact ih.mul hf

theorem MatJet.trace {F : ℝ → RealM} {U V : M} (hf : MatJet F U V) :
    Jet (fun t => (F t).trace) U.trace V.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Jet.sum _ (fun i => hf i i)

theorem testLift (i : Site) : Lift (test 11 1 i) (point i) := by
  fin_cases i
  · refine ⟨3,2, ?_, ?_, ?_⟩
    · exact .of_mul_eq_one 5101 (by decide +kernel)
    · norm_num [test]
    · decide +kernel
  · refine ⟨-1,2, ?_, ?_, ?_⟩
    · exact .of_mul_eq_one 5101 (by decide +kernel)
    · norm_num [test]
    · decide +kernel
  · refine ⟨-1,5, ?_, ?_, ?_⟩
    · exact .of_mul_eq_one 8161 (by decide +kernel)
    · norm_num [test]
    · decide +kernel
  · exact Lift.one
  · simpa [test, point] using Lift.nat 2
  · simpa [test, point] using Lift.nat 3
  · simpa [test, point] using Lift.nat 4
  · exact Lift.one
  · exact Lift.zero
  · exact Lift.zero

abbrev testAxis := axis (test 11 1)

theorem axis_jet (l i : Site) : Jet (fun t => testAxis l t i) (point i) (shift l i) := by
  have hl := testLift i
  simp only [testAxis, axis, shift]
  by_cases h : l = i
  · simp only [if_pos h]
    simpa only [add_zero] using (Jet.const hl).add Jet.id
  · simp only [if_neg h, add_zero]; exact Jet.const hl

theorem eleven_jet : Jet (fun _ => (11:ℝ)⁻¹) 7419 7419 := by
  apply Jet.const
  exact (show Lift 11 11 by simpa using Lift.nat 11).inv eleven_unit

theorem b_jet (l : Fin 10) :
    Jet (fun t => realB 11 (testAxis l t)) (b point) (b (shift l)) :=
  ((((Jet.const Lift.one).add (axis_jet l 0)).add (axis_jet l 1)).sub
    (axis_jet l 2)).mul eleven_jet

theorem x_jet (l : Fin 10) (i : Site) :
    Jet (fun t => realX 11 (testAxis l t) i.val) (x point i) (x (shift l) i) := by
  simp only [realX, x]
  by_cases hi : i.val % 2 = 0
  · simp only [if_pos hi]
    exact ((Jet.const Lift.one).add (axis_jet l 0)).sub ((Jet.const (Lift.nat i.val)).mul (b_jet l))
  · simp only [if_neg hi]
    exact ((((Jet.const (Lift.nat i.val)).add (Jet.const Lift.one)).mul
      (b_jet l)).sub (Jet.const Lift.one)).sub (axis_jet l 0)

theorem y_jet (l : Fin 10) (i : Site) :
    Jet (fun t => realY 11 (testAxis l t) i.val) (y point i) (y (shift l) i) :=
  (b_jet l).sub (x_jet l i)

theorem pair_jet (r s : ℝ → ℝ) (w : ℝ → ℕ → ℝ) (a a' b b' : R)
    (u v : Site → R) (parity : ℕ) (hr : Jet r a a') (hs : Jet s b b')
    (hw : ∀ i, Jet (fun t => w t (i : Site).val) (u i) (v i))
    (hu : ∀ i, u i * (u i)⁻¹ = 1) (hv : ∀ i, v i * (v i)⁻¹ = 1) :
    MatJet (fun t => realPair Fin.val (r t) (s t) (w t) parity)
      (pair a b u parity) (pair a' b' v parity) := by
  have hd (i) := ((hr.mul hr).sub (hs.mul hs)).mul ((hw i).inv (hu i) (hv i))
  intro i j
  simp only [realPair, pair, Matrix.of_apply]
  split_ifs
  · exact hd i
  · exact Jet.const Lift.one
  · have h₂ : Lift 2 2 := by simpa using Lift.nat 2
    exact (((Jet.const h₂).mul ((hr.mul hr).add (hs.mul hs))).sub
      ((hw j).mul (hw j))).sub ((hd j).mul (hd j))
  · exact Jet.const Lift.zero

theorem raw_jet (l : Fin 10) :
    MatJet (fun t => fieldK Fin.val 11 (testAxis l t)) (raw point) (raw (shift l)) := by
  have hH := pair_jet (fun _ => 1) (fun t => testAxis l t 0) (fun t => realX 11 (testAxis l t))
    _ _ _ _ _ _ 1 (Jet.const Lift.one) (axis_jet l 0) (x_jet l)
    (fun j => congrArg Prod.fst (denominator_units j).1)
    (fun j => congrArg Prod.fst ((denominator_units j).2 l))
  have hG := pair_jet (fun t => testAxis l t 1) (fun t => testAxis l t 2) (fun t => realY 11 (testAxis l t))
    _ _ _ _ _ _ 0 (axis_jet l 1) (axis_jet l 2) (y_jet l)
    (fun j => congrArg Prod.snd (denominator_units j).1)
    (fun j => congrArg Prod.snd ((denominator_units j).2 l))
  intro i j
  have h := (((axis_jet l 5).mul (hH i j)).add ((axis_jet l 6).mul (hG i j))).add
    ((axis_jet l 7).mul (((hH.mul hG) i j).add ((hG.mul hH) i j)))
  simp only [fieldK, fieldH, fieldG, raw, Matrix.of_apply, mul10_eq]
  by_cases he : i = j
  · simp only [if_pos he]
    have ha := (((axis_jet l 3).mul (x_jet l i)).mul (x_jet l i)).add
      ((axis_jet l 4).mul (x_jet l i))
    by_cases h9 : i.val = 9
    · simp only [if_pos h9]
      exact h.add ((ha.add (axis_jet l 8)).add (axis_jet l 9))
    · simp only [if_neg h9, add_zero]
      exact h.add (ha.add (axis_jet l 8))
  · simp only [if_neg he, add_zero]; exact h

theorem moment_jet (l j : Site) :
    Jet (fun t => fieldMoment Fin.val 11 (testAxis l t) j.val (ι := Site))
      (moment point j) (moment (shift l) j) := by
  rw [moment_eq, moment_eq]
  exact ((raw_jet l).pow j.val).trace

open Word.RankCheck (reduce reduce_eq)

theorem derivative_lift (i j : Fin 10) :
    ∃ r : R, Lift (testJac 11 1 i j) r ∧ reduce r = jacMod i j := by
  obtain ⟨_,d,r,hd,hr,he⟩ := moment_jet i j
  refine ⟨r, ?_, ?_⟩
  · rw [testJac, Matrix.of_apply, hd.deriv]
    exact hr
  · have h := finite_differences i j
    rw [he, add_sub_cancel_left] at h
    rw [reduce_eq _ _ h, map_natCast, ZMod.natCast_zmod_val]

/-- Nonvanishing of the actual matrix of the 100 real partial derivatives
at the ten-site test point. -/
theorem real_jacobian_nonsingular : (testJac 11 1).det ≠ 0 := by
  choose r hr he using derivative_lift
  let B : Matrix (Fin 10) (Fin 10) R := Matrix.of r
  have hB : reduce.mapMatrix B = jacMod := Matrix.ext he
  intro hz
  have hzero : B.det = 0 := (Lift.det (A := testJac 11 1) (B := B) hr).eq_zero hz
  apply jacMod_nonsingular
  rw [← hB, ← RingHom.map_det, hzero, map_zero]

end SynchronousBinary.Tsirelson.AppendixA

