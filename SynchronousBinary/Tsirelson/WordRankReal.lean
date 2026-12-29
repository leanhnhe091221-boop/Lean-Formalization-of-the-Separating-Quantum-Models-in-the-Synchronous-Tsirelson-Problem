import SynchronousBinary.Tsirelson.WordRankCheck
import SynchronousBinary.Tsirelson.WordJets

/-! The nine-site calculation over the reals. The modular computation
detects a nonzero determinant of actual derivatives, evaluated at the
specific point of Appendix A.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.RankCheck
open Matrix

abbrev RealM := Matrix Site Site ℝ
abbrev RealParams := Fin 8 → ℝ

def base : Fin 8 → ℕ := ![2,3,4,1,2,3,4,1]
def realPoint : RealParams := fun i => base i
def axis (l : Fin 8) (t : ℝ) : RealParams :=
  fun j => realPoint j + if l = j then t else 0

def realB (p : RealParams) : ℝ := (1 + p 0 + p 1 - p 2) * (9:ℝ)⁻¹
def realX (p : RealParams) (i : Site) : ℝ :=
  if i.val % 2 = 0 then 1+p 0-i.val*realB p else (i.val+1:ℝ)*realB p - 1 - p 0
def realY (p : RealParams) (i : Site) : ℝ := realB p - realX p i

def realPair (r s : ℝ) (w : Site → ℝ) (parity : ℕ) : RealM :=
  let d := fun i => (r*r-s*s) * (w i)⁻¹
  Matrix.of fun i j =>
    if i = j then d i
    else if i.val % 2 = parity ∧ j.val = i.val+1 then 1
    else if j.val % 2 = parity ∧ i.val = j.val+1 then
      2*(r*r+s*s)-w j*w j-d j*d j
    else 0

def realRaw (p : RealParams) : RealM :=
  let H := realPair 1 (p 0) (realX p) 1
  let G := realPair (p 1) (p 2) (realY p) 0
  Matrix.of fun i j =>
    p 5 * H i j + p 6 * G i j + p 7 * ((H*G) i j + (G*H) i j) +
      if i = j then p 3 * realX p i * realX p i + p 4 * realX p i else 0

def realCentered (p : RealParams) : RealM :=
  Matrix.of fun i j => realRaw p i j - if i = j then (realRaw p).trace * (9:ℝ)⁻¹ else 0

def realMoment (p : RealParams) (l : Fin 8) := ((realCentered p)^(l.val+2)).trace
def realJacobian : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => deriv (fun t => realMoment (axis i t) j) 0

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

theorem axis_jet (l i : Fin 8) : Jet (fun t => axis l t i) (point i) (shift l i) := by
  have he : point i = ((base i) : R) := by fin_cases i <;> decide +kernel
  have hl : Lift (realPoint i) (point i) := by
    rw [he]
    exact Lift.nat (base i)
  simp only [axis, shift]
  by_cases h : l = i
  · simp only [if_pos h]
    simpa only [add_zero] using (Jet.const hl).add Jet.id
  · simp only [if_neg h, add_zero]; exact Jet.const hl

theorem nine_jet : Jet (fun _ => (9:ℝ)⁻¹) 2267 2267 := by
  apply Jet.const
  exact (show Lift 9 9 by simpa using Lift.nat 9).inv nine_unit

theorem b_jet (l : Fin 8) :
    Jet (fun t => realB (axis l t)) (b point) (b (shift l)) :=
  ((((Jet.const Lift.one).add (axis_jet l 0)).add (axis_jet l 1)).sub
    (axis_jet l 2)).mul nine_jet

theorem x_jet (l : Fin 8) (i : Site) :
    Jet (fun t => realX (axis l t) i) (x point i) (x (shift l) i) := by
  simp only [realX, x]
  by_cases hi : i.val % 2 = 0
  · simp only [if_pos hi]
    exact ((Jet.const Lift.one).add (axis_jet l 0)).sub ((Jet.const (Lift.nat i.val)).mul (b_jet l))
  · simp only [if_neg hi]
    exact ((((Jet.const (Lift.nat i.val)).add (Jet.const Lift.one)).mul
      (b_jet l)).sub (Jet.const Lift.one)).sub (axis_jet l 0)

theorem y_jet (l : Fin 8) (i : Site) :
    Jet (fun t => realY (axis l t) i) (y point i) (y (shift l) i) :=
  (b_jet l).sub (x_jet l i)

theorem pair_jet (r s : ℝ → ℝ) (w : ℝ → Site → ℝ) (a a' b b' : R)
    (u v : Site → R) (parity : ℕ) (hr : Jet r a a') (hs : Jet s b b')
    (hw : ∀ i, Jet (fun t => w t i) (u i) (v i))
    (hu : ∀ i, u i * (u i)⁻¹ = 1) (hv : ∀ i, v i * (v i)⁻¹ = 1) :
    MatJet (fun t => realPair (r t) (s t) (w t) parity)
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

theorem raw_jet (l : Fin 8) :
    MatJet (fun t => realRaw (axis l t)) (raw point) (raw (shift l)) := by
  have hH := pair_jet (fun _ => 1) (fun t => axis l t 0) (fun t => realX (axis l t))
    _ _ _ _ _ _ 1 (Jet.const Lift.one) (axis_jet l 0) (x_jet l)
    (fun j => congrArg Prod.fst (denominator_units j).1)
    (fun j => congrArg Prod.fst ((denominator_units j).2 l))
  have hG := pair_jet (fun t => axis l t 1) (fun t => axis l t 2) (fun t => realY (axis l t))
    _ _ _ _ _ _ 0 (axis_jet l 1) (axis_jet l 2) (y_jet l)
    (fun j => congrArg Prod.snd (denominator_units j).1)
    (fun j => congrArg Prod.snd ((denominator_units j).2 l))
  intro i j
  have h := (((axis_jet l 5).mul (hH i j)).add ((axis_jet l 6).mul (hG i j))).add
    ((axis_jet l 7).mul (((hH.mul hG) i j).add ((hG.mul hH) i j)))
  simp only [realRaw, raw, Matrix.of_apply, mul9_eq]
  by_cases he : i = j
  · simp only [if_pos he]
    exact h.add ((((axis_jet l 3).mul (x_jet l i)).mul (x_jet l i)).add
      ((axis_jet l 4).mul (x_jet l i)))
  · simp only [if_neg he, add_zero]; exact h

theorem centered_jet (l : Fin 8) :
    MatJet (fun t => realCentered (axis l t)) (centered point) (centered (shift l)) := by
  intro i j
  simp only [realCentered, centered, Matrix.of_apply, trace9_eq]
  by_cases he : i = j
  · simp only [if_pos he]
    exact (raw_jet l i j).sub ((raw_jet l).trace.mul nine_jet)
  · simp only [if_neg he, sub_zero]; exact raw_jet l i j

theorem moment_jet (l j : Fin 8) :
    Jet (fun t => realMoment (axis l t) j) (moment point j) (moment (shift l) j) := by
  rw [moment_eq, moment_eq]
  exact ((centered_jet l).pow (j.val+1)).trace


def reduce : R →+* ZMod 101 :=
  ZMod.castHom (show 101 ∣ 10201 by decide) (ZMod 101)

theorem reduce_eq (u v : R) (h : 101*u = 101*v) : reduce u = reduce v := by
  have hm : 101 * u.val ≡ 101 * v.val [MOD 101 * 101] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
    exact h
  have h₁ : u.val ≡ v.val [MOD 101] := Nat.ModEq.mul_left_cancel' (by decide : 101 ≠ 0) hm
  rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, map_natCast, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁

theorem derivative_lift (i j : Fin 8) :
    ∃ r : R, Lift (realJacobian i j) r ∧ reduce r = momentJacobian i j := by
  obtain ⟨_,d,r,hd,hr,he⟩ := moment_jet i j
  refine ⟨r, ?_, ?_⟩
  · rw [realJacobian, Matrix.of_apply, hd.deriv]
    exact hr
  · have h := finite_differences i j
    rw [he, add_sub_cancel_left] at h
    rw [reduce_eq _ _ h, map_natCast, ZMod.natCast_zmod_val]

/-- Nonvanishing of the actual matrix of the 64 real partial derivatives
at the nine-site test point. -/
theorem real_jacobian_nonsingular : realJacobian.det ≠ 0 := by
  choose r hr he using derivative_lift
  let B : Matrix (Fin 8) (Fin 8) R := Matrix.of r
  have hB : reduce.mapMatrix B = momentJacobian := Matrix.ext he
  intro hz
  have hzero : B.det = 0 := (Lift.det (A := realJacobian) (B := B) hr).eq_zero hz
  apply jacobian_nonsingular
  rw [← hB, ← RingHom.map_det, hzero, map_zero]

end SynchronousBinary.Tsirelson.Word.RankCheck
