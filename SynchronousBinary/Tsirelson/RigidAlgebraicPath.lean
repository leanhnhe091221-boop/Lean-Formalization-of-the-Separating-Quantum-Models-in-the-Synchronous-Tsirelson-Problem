import SynchronousBinary.Tsirelson.RigidMoving
import Mathlib.LinearAlgebra.Lagrange

/-! A finite algebraic version of the reflection argument for stability in
trace norm geometry. In the quotient by errors of order η one cannot invoke
C⋆ functional calculus. Alternating differences yield a polynomial identity
with simple roots in the bounded spectral window. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open Polynomial
variable {A : Type*} [Ring A] [Algebra ℝ A]

def shift (D : A) (t : ℝ) := D + t • (1 : A)
def up (b : ℝ) (k : ℕ) : ℝ[X] := X - C (2-k*b)
def down (b : ℝ) (k : ℕ) : ℝ[X] := -(X + C (2+k*b))
def factor (b : ℝ) (k : ℕ) : ℝ[X] := up b k * down b k

lemma factor_eval (D : A) (b : ℝ) (k : ℕ) :
    aeval D (factor b k) = (4:ℝ) • (1 : A) - shift D (k*b) * shift D (k*b) := by
  simp only [factor,up,down,map_mul,map_neg,map_add,map_sub,aeval_C,aeval_X,
    Algebra.algebraMap_eq_smul_one,shift,mul_neg,sub_mul,mul_add,add_mul,smul_mul_assoc,
    mul_smul_comm,mul_one,one_mul]
  module

lemma add_shift (D : A) (u v : ℝ) : shift (shift D u) v = shift D (u+v) := by
  unfold shift; module

lemma pass_shift {D W Z : A} (h : D*W=W*Z) (t : ℝ) : shift D t * W = W * shift Z t := by
  rw [shift,shift,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h]

lemma pair_id {S T : A} (hs : S*S=1) (ht : T*T=1) :
    (S+T)*(S-T) = -((S-T)*(S+T)) ∧
    (S-T)*(S-T) = (4:ℝ) • (1:A) - (S+T)*(S+T) := by
  simp only [sub_mul,add_mul,mul_add,mul_sub,hs,ht]
  constructor <;> module

variable [StarRing A]

structure Alternating (D R L : A) (b : ℝ) : Prop where
  adjR : IsSelfAdjoint R
  adjL : IsSelfAdjoint L
  a : D*R = -(R*D)
  c : D*L = (2*b) • L - L*D
  r : R*R = (4:ℝ) • (1:A) - D*D
  s : L*L = (4:ℝ) • (1:A) - ((b • (1:A))-D) * ((b • (1:A))-D)

lemma alternating {S T U V : A} {b : ℝ}
    (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T) (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S=1) (hT : T*T=1) (hU : U*U=1) (hV : V*V=1)
    (he : (S+T)+(U+V)=b • (1:A)) :
    Alternating (S+T) (S-T) (U-V) b := by
  refine ⟨hs.sub ht,hu.sub hv,(pair_id hS hT).1,?_,(pair_id hS hT).2,?_⟩
  · have h := (pair_id hU hV).1
    rw [show S+T = b • (1:A) - (U+V) by rw [← he,add_sub_cancel_right],
      sub_mul,mul_sub (U-V) (b • (1:A)),smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h]
    module
  · rw [← he,add_sub_cancel_left]
    exact (pair_id hU hV).2

namespace Alternating
variable {D R L : A} {b : ℝ} (h : Alternating D R L b)
include h

lemma step : D*(L*R) = L*R*shift D (2*b) := by
  rw [← mul_assoc,h.c,sub_mul,smul_mul_assoc,mul_assoc L D,h.a,mul_neg,shift,
    mul_add,mul_smul_comm,mul_one,mul_assoc L R]
  module

lemma power (m : ℕ) :
    D*(L*R)^m = (L*R)^m * shift D ((2*m:ℕ)*b) := by
  induction m with
  | zero => simp [shift]
  | succ m ih =>
    have hs : (↑(2*(m+1):ℕ):ℝ)*b = ↑(2*m:ℕ)*b+2*b := by push_cast; ring
    rw [pow_succ',← mul_assoc,h.step,mul_assoc,pass_shift ih,← mul_assoc,add_shift,hs]

lemma step_gram :
    star (L*R) * (L*R) = ((4:ℝ) • (1:A)-D*D) *
      ((4:ℝ) • (1:A)-shift D b*shift D b) := by
  have hx : (b • (1:A) - D) * R = R * shift D b := by
    rw [sub_mul,smul_mul_assoc,one_mul,h.a,shift,mul_add,mul_smul_comm,mul_one]
    abel
  have hmid : (L*L)*R = R*((4:ℝ) • (1:A)-shift D b*shift D b) := by
    rw [h.s,sub_mul,mul_assoc,hx,← mul_assoc (b • (1:A)-D),hx,mul_assoc,
      smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,mul_one]
  rw [star_mul,h.adjR.star_eq,h.adjL.star_eq,mul_assoc,← mul_assoc L L,hmid,
    ← mul_assoc R R,h.r]

lemma translated_gram {W : A} {t : ℝ} (hw : D*W=W*shift D t) :
    (star (L*R) * (L*R)) * W = W * (((4:ℝ) • (1:A)-shift D t*shift D t) *
      ((4:ℝ) • (1:A)-shift D (t+b)*shift D (t+b))) := by
  have hsub {X Y : A} (hx : X * W = W * Y) :
      ((4:ℝ) • (1:A)-X*X)*W = W*((4:ℝ) • (1:A)-Y*Y) := by
    rw [sub_mul,mul_assoc,hx,← mul_assoc X W,hx,mul_assoc,mul_sub,smul_mul_assoc,mul_smul_comm,
      mul_one,one_mul]
  have hh := pass_shift hw b
  rw [add_shift] at hh
  rw [h.step_gram,mul_assoc,hsub hh,← mul_assoc,hsub hw,mul_assoc]

lemma gram (m : ℕ) :
    star ((L*R)^m) * (L*R)^m = aeval D (∏ k ∈ Finset.range (2*m), factor b k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (↑(2*m+1:ℕ):ℝ)*b = ↑(2*m:ℕ)*b+b := by push_cast; ring
    rw [pow_succ',star_mul,mul_assoc,← mul_assoc (star (L*R)),mul_assoc (star (L*R))]
    rw [← mul_assoc (star (L*R)),h.translated_gram (h.power m),← mul_assoc,ih]
    rw [show 2*(m+1) = 2*m+1+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ,
      map_mul,map_mul,factor_eval,factor_eval,e,mul_assoc]

end Alternating

def Drifts (D : A) : Prop := ∀ t : ℝ, 4 < t → ∀ W : A, D*W=W*shift D t → W = 0
def LowerBound (D : A) : Prop := ∀ t : ℝ, 2 ≤ t → IsUnit (shift D t)

omit [StarRing A] in
lemma down_units {D : A} (h : LowerBound D) (b : ℝ) (hb : 0 < b) (m : ℕ) :
    IsUnit (aeval D (∏ k ∈ Finset.range m,down b k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ,map_mul]
    apply ih.mul
    rw [down,map_neg,map_add,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,IsUnit.neg_iff]
    exact h _ (le_add_of_nonneg_right (by positivity))

lemma annihilator {D R L : A} (n : ℕ)
    (h : Alternating D R L (4/size n)) (hd : Drifts D) (hl : LowerBound D) :
    aeval D (∏ k ∈ Finset.range (2*n+1),up (4/size n) k) = 0 := by
  let b := 4 / size n
  have hb : 0 < b := div_pos (by norm_num) (size_pos n)
  have hd₁ : (↑(2*n+1:ℕ):ℝ)*b = 4 := mul_div_cancel₀ _ (size_pos n).ne'
  have hx : 4 < (↑(2*(n+1):ℕ):ℝ)*b := by
    rw [show 2*(n+1)=2*n+1+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,hd₁]
    linarith
  have hg := h.gram (n+1)
  rw [hd _ hx _ (h.power (n+1)),mul_zero] at hg
  have he : aeval D (∏ k ∈ Finset.range (2*(n+1)),up b k) = 0 := by
    apply (down_units hl b hb (2*(n+1))).mul_left_eq_zero.mp
    rw [← map_mul,← Finset.prod_mul_distrib]
    exact hg.symm
  have hu : IsUnit (aeval D (up b (2*n+1))) := by
    rw [up,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,hd₁,
      show (2:ℝ)-4 = -2 by norm_num,neg_smul,sub_neg_eq_add]
    exact hl 2 le_rfl
  rw [show 2*(n+1) = 2*n+1+1 by omega,Finset.prod_range_succ,map_mul] at he
  exact hu.mul_left_eq_zero.mp he

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
