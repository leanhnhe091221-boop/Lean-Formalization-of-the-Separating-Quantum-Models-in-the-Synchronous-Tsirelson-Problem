import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Reduction modulo 101² of rational functions with unit denominators.
A Jet relates one real parameter curve to its two modular evaluations.
Its derivative is the ordinary real derivative at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
abbrev ModSq := ZMod 10201

def Lift (x : ℝ) (u : ModSq) : Prop :=
  ∃ a d : ℤ, IsUnit (d : ModSq) ∧ x * d = a ∧ u * d = a

namespace Lift
variable {x y : ℝ} {u v : ModSq}

theorem int (a : ℤ) : Lift a a := ⟨a, 1, by simp⟩
theorem nat (a : ℕ) : Lift a a := by simpa using int a
theorem zero : Lift 0 0 := by simpa using int 0
theorem one : Lift 1 1 := by simpa using int 1

theorem add (hx : Lift x u) (hy : Lift y v) : Lift (x+y) (u+v) := by
  obtain ⟨a,d,hd,ha,hu⟩ := hx
  obtain ⟨b,e,he,hb,hv⟩ := hy
  refine ⟨a*e+b*d,d*e,by rw [Int.cast_mul]; exact hd.mul he,?_,?_⟩
  · push_cast
    linear_combination (e:ℝ) * ha + (d:ℝ) * hb
  · push_cast
    linear_combination (e:ModSq) * hu + (d:ModSq) * hv

theorem neg (hx : Lift x u) : Lift (-x) (-u) := by
  obtain ⟨a,d,hd,ha,hu⟩ := hx
  exact ⟨-a,d,hd,by simp [ha],by simp [hu]⟩

theorem sub (hx : Lift x u) (hy : Lift y v) : Lift (x-y) (u-v) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem mul (hx : Lift x u) (hy : Lift y v) : Lift (x*y) (u*v) := by
  obtain ⟨a,d,hd,ha,hu⟩ := hx
  obtain ⟨b,e,he,hb,hv⟩ := hy
  refine ⟨a*b,d*e,by rw [Int.cast_mul]; exact hd.mul he,?_,?_⟩
  · push_cast
    rw [mul_mul_mul_comm, ha, hb]
  · push_cast
    rw [mul_mul_mul_comm, hu, hv]

theorem eq_zero (hx : Lift x u) (hz : x = 0) : u = 0 := by
  obtain ⟨a,d,hd,ha,hu⟩ := hx
  rw [hz, zero_mul] at ha
  have h : a = 0 := by exact_mod_cast ha.symm
  apply hd.mul_right_cancel
  rw [hu, h, Int.cast_zero, zero_mul]

theorem inv (hx : Lift x u) (huv : u*v = 1) : Lift x⁻¹ v := by
  have hn : x ≠ 0 := by
    intro e
    rw [hx.eq_zero e, zero_mul] at huv
    exact (by decide +kernel : (0:ModSq) ≠ 1) huv
  obtain ⟨a,d,hd,ha,hu⟩ := hx
  have hu' : IsUnit u := .of_mul_eq_one v huv
  refine ⟨d,a,hu ▸ hu'.mul hd,?_,?_⟩
  · rw [← ha, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · rw [← hu, ← mul_assoc, mul_comm v u, huv, one_mul]

theorem sum {α : Type*} (s : Finset α) {f : α → ℝ} {g : α → ModSq}
    (h : ∀ i, Lift (f i) (g i)) : Lift (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih

theorem prod {α : Type*} (s : Finset α) {f : α → ℝ} {g : α → ModSq}
    (h : ∀ i, Lift (f i) (g i)) : Lift (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

theorem det {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {B : Matrix α α ModSq} (h : ∀ i j, Lift (A i j) (B i j)) :
    Lift A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply sum
  intro σ
  exact (int (Equiv.Perm.sign σ)).mul (prod _ (fun i => h (σ i) i))
end Lift

def Jet (f : ℝ → ℝ) (u v : ModSq) : Prop :=
  Lift (f 0) u ∧ ∃ d : ℝ, ∃ r : ModSq, HasDerivAt f d 0 ∧ Lift d r ∧ v = u + 101*r

namespace Jet
variable {f g : ℝ → ℝ} {u v w z : ModSq}

theorem const {a : ℝ} {b : ModSq} (h : Lift a b) : Jet (fun _ => a) b b :=
  ⟨h,0,0,hasDerivAt_const _ _,Lift.zero,by simp⟩

theorem id : Jet (fun t => t) 0 101 :=
  ⟨Lift.zero,1,1,hasDerivAt_id' _,Lift.one,by simp⟩

theorem add (hf : Jet f u v) (hg : Jet g w z) :
    Jet (fun t => f t + g t) (u + w) (v + z) := by
  obtain ⟨h,d,r,hd,hr,rfl⟩ := hf
  obtain ⟨k,e,s,he,hs,rfl⟩ := hg
  exact ⟨h.add k,d+e,r+s,hd.add he,hr.add hs,by ring⟩

theorem sub (hf : Jet f u v) (hg : Jet g w z) :
    Jet (fun t => f t - g t) (u - w) (v - z) := by
  obtain ⟨h,d,r,hd,hr,rfl⟩ := hf
  obtain ⟨k,e,s,he,hs,rfl⟩ := hg
  exact ⟨h.sub k,d-e,r-s,hd.sub he,hr.sub hs,by ring⟩

theorem sq_zero : (101 : ModSq)^2 = 0 := by decide +kernel

theorem mul (hf : Jet f u v) (hg : Jet g w z) :
    Jet (fun t => f t * g t) (u * w) (v * z) := by
  obtain ⟨h,d,r,hd,hr,rfl⟩ := hf
  obtain ⟨k,e,s,he,hs,rfl⟩ := hg
  refine ⟨h.mul k,d*g 0+f 0*e,r*w+u*s,hd.mul he,(hr.mul k).add (h.mul hs),?_⟩
  linear_combination r*s*sq_zero

theorem inv (hf : Jet f u v) (hu : u*u⁻¹ = 1) (hv : v*v⁻¹ = 1) :
    Jet (fun t => (f t)⁻¹) u⁻¹ v⁻¹ := by
  obtain ⟨h,d,r,hd,hr,hh⟩ := hf
  have hn : f 0 ≠ 0 := by
    intro e
    rw [h.eq_zero e, zero_mul] at hu
    exact (by decide +kernel : (0:ModSq) ≠ 1) hu
  refine ⟨h.inv hu,-d / (f 0)^2,-r*u⁻¹*u⁻¹,hd.inv hn,?_,?_⟩
  · rw [div_eq_mul_inv, ← inv_pow, sq, ← mul_assoc]
    exact (hr.neg.mul (h.inv hu)).mul (h.inv hu)
  · apply (IsUnit.of_mul_eq_one v⁻¹ hv).mul_left_cancel
    rw [hv, hh]
    linear_combination (101*r*u⁻¹-1)*hu + (r^2*u⁻¹^2)*sq_zero

theorem sum {α : Type*} (s : Finset α) {F : ℝ → α → ℝ} {U V : α → ModSq}
    (h : ∀ i, Jet (fun t => F t i) (U i) (V i)) :
    Jet (fun t => ∑ i ∈ s, F t i) (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const Lift.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih
end Jet
end SynchronousBinary.Tsirelson.Word
