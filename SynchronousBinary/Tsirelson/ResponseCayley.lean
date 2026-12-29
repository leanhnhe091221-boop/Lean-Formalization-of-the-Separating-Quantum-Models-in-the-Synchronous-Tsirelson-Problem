import SynchronousBinary.Tsirelson.ResponseAnalytic
import SynchronousBinary.Tsirelson.ResponseGauge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Module

/-! A rational unitary chart in place of the exponential in Lemma 7.2.
The identity `rotate_sub` is the integrated commutator identity in this chart. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology
set_option maxHeartbeats 800000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def denom (x : A) : A := 1 - (1/2:ℝ) • x
def resolv (x : A) : A := Ring.inverse (denom x)
def Regular (x : A) : Prop := IsUnit (denom x) ∧ IsUnit (denom (-x))
def cay (x : A) : A := resolv x + resolv x - 1
def rotate (x y : A) := cay x * y * cay (-x)
def twirl (x y : A) := resolv x * y * resolv (-x)

@[simp] theorem denom_zero : denom (0:A) = 1 := by simp [denom]
@[simp] theorem resolv_zero : resolv (0:A) = 1 := by simp [resolv]
@[simp] theorem regular_zero : Regular (0:A) := by simp [Regular]
@[simp] theorem cay_zero : cay (0:A) = 1 := by simp [cay]
@[simp] theorem rotate_zero (y : A) : rotate 0 y = y := by simp [rotate]
@[simp] theorem twirl_zero (y : A) : twirl 0 y = y := by simp [twirl]
@[simp] theorem twirl_right_zero (x : A) : twirl x 0 = 0 := by simp [twirl]
theorem Regular.neg {x : A} (h : Regular x) : Regular (-x) :=
  ⟨h.2,by rw [neg_neg]; exact h.1⟩

theorem denom_add (x : A) : denom x + denom (-x) = 1+1 := by
  unfold denom
  rw [smul_neg]
  abel

theorem denom_cay {x : A} (h : Regular x) : denom x * cay x = denom (-x) := by
  have hr : denom x * resolv x = 1 := Ring.mul_inverse_cancel _ h.1
  rw [cay, mul_sub,mul_add,hr,mul_one,←denom_add x]
  abel

theorem cay_denom {x : A} (h : Regular x) : cay x * denom x = denom (-x) := by
  have hr : resolv x * denom x = 1 := Ring.inverse_mul_cancel _ h.1
  rw [cay, sub_mul,add_mul,hr,one_mul,←denom_add x]
  abel

theorem cay_inv {x : A} (h : Regular x) : cay x * cay (-x) = 1 := by
  apply h.1.mul_left_cancel
  rw [←mul_assoc, denom_cay h, denom_cay h.neg, neg_neg, mul_one]

theorem resolv_cay {x : A} (h : Regular x) : resolv (-x) * cay x = resolv x := by
  apply h.1.mul_right_cancel
  rw [mul_assoc,cay_denom h]
  exact (Ring.inverse_mul_cancel _ h.2).trans (Ring.inverse_mul_cancel _ h.1).symm

theorem cay_resolv {x : A} (h : Regular x) : cay x * resolv (-x) = resolv x := by
  apply h.1.mul_left_cancel
  rw [←mul_assoc,denom_cay h]
  exact (Ring.mul_inverse_cancel _ h.2).trans (Ring.mul_inverse_cancel _ h.1).symm

theorem rotate_sub {x : A} (h : Regular x) (y : A) :
    rotate x y - y = bracket x (twirl x y) := by
  have hx : x * resolv x = resolv x + resolv x - (1+1) := by
    have e : denom x * resolv x = 1 := Ring.mul_inverse_cancel _ h.1
    rw [denom,sub_mul,one_mul,smul_mul_assoc] at e
    rw [← e]
    module
  have hy : resolv (-x) * x = 1+1 - (resolv (-x)+resolv (-x)) := by
    have e : resolv (-x) * denom (-x) = 1 := Ring.inverse_mul_cancel _ h.2
    rw [denom,mul_sub,mul_one,mul_smul_comm,mul_neg,smul_neg] at e
    rw [← e]
    module
  unfold rotate bracket twirl cay
  rw [←mul_assoc x,←mul_assoc x,hx,mul_assoc _ (resolv (-x)) x,hy]
  noncomm_ring

theorem rotate_mul {x : A} (h : Regular x) (y z : A) :
    rotate x y * rotate x z = rotate x (y*z) := by
  have e := cay_inv h.neg
  rw [neg_neg] at e
  unfold rotate
  simp only [mul_assoc,show ∀ a : A, cay (-x)*(cay x*a)=a from
    fun a => by rw [←mul_assoc,e,one_mul]]

theorem bracket_rotate {x : A} (h : Regular x) (y z : A) :
    bracket y (rotate x z) = rotate x (bracket (rotate (-x) y) z) := by
  have e := cay_inv h
  have e' : rotate x (rotate (-x) y) = y := by
    unfold rotate
    rw [neg_neg]
    simp only [mul_assoc,show ∀ a : A, cay x*(cay (-x)*a)=a from
      fun a => by rw [←mul_assoc,e,one_mul],e,mul_one]
  have hs (a b : A) : rotate x (a-b) = rotate x a - rotate x b := by
    unfold rotate
    rw [mul_sub,sub_mul]
  rw [bracket,bracket,hs,←rotate_mul h,←rotate_mul h,e']

section Star
variable [StarRing A] [StarModule ℝ A]

@[simp] theorem star_resolv (x : A) : star (resolv x) = resolv (star x) := by
  simp [resolv,← Ring.inverse_star,denom,star_smul]
@[simp] theorem star_cay (x : A) : star (cay x) = cay (star x) := by simp [cay]

theorem star_rotate {x : A} (h : star x = -x) (y : A) :
    star (rotate x y) = rotate x (star y) := by simp [rotate,h,mul_assoc]

theorem star_twirl {x : A} (h : star x = -x) (y : A) :
    star (twirl x y) = twirl x (star y) := by simp [twirl,h,mul_assoc]

end Star

variable [CompleteSpace A]

theorem regular_nhds : ∀ᶠ x in 𝓝 (0:A), Regular x := by
  have hd : Continuous (denom (A := A)) := by unfold denom; fun_prop
  have hn : ∀ᶠ y in 𝓝 (denom (0:A)), IsUnit y :=
    Units.isOpen.mem_nhds regular_zero.1
  exact ((hd.tendsto 0).eventually hn).and
    (((hd.comp continuous_neg).tendsto 0).eventually (by simpa using hn))

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → A} {a : D}

theorem analytic_resolv (hf : AnalyticAt ℝ f a) (h : Regular (f a)) :
    AnalyticAt ℝ (fun z => resolv (f z)) a := by
  have hd : AnalyticAt ℝ (fun z => denom (f z)) a := by unfold denom; fun_prop
  have hi : AnalyticAt ℝ Ring.inverse (denom (f a)) := analyticAt_inverse h.1.unit
  exact hi.comp (f := fun z => denom (f z)) hd

theorem analytic_cay (hf : AnalyticAt ℝ f a) (h : Regular (f a)) :
    AnalyticAt ℝ (fun z => cay (f z)) a :=
  ((analytic_resolv hf h).add (analytic_resolv hf h)).sub analyticAt_const

theorem analytic_rotate {g : D → A} (hf : AnalyticAt ℝ f a) (h : Regular (f a))
    (hg : AnalyticAt ℝ g a) : AnalyticAt ℝ (fun z => rotate (f z) (g z)) a :=
  ((analytic_cay hf h).mul hg).mul (analytic_cay hf.neg h.neg)

theorem analytic_twirl {g : D → A} (hf : AnalyticAt ℝ f a) (h : Regular (f a))
    (hg : AnalyticAt ℝ g a) : AnalyticAt ℝ (fun z => twirl (f z) (g z)) a :=
  ((analytic_resolv hf h).mul hg).mul (analytic_resolv hf.neg h.neg)

variable {x : ℝ → A} {v : A} {t : ℝ}

theorem deriv_resolv (hx : HasDerivAt x v t) (h : Regular (x t)) :
    HasDerivAt (fun s => resolv (x s))
      ((1/2:ℝ) • (resolv (x t) * v * resolv (x t))) t := by
  have hd : HasDerivAt (fun s => denom (x s)) (-((1/2:ℝ) • v)) t := by
    simpa only [zero_sub] using! (hasDerivAt_const t (1:A)).sub (hx.const_smul (1/2:ℝ))
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ A (resolv (x t)) (resolv (x t)))) (denom (x t)) := by
    rw [resolv,Ring.inverse_of_isUnit h.1]
    exact hasFDerivAt_ringInverse h.1.unit
  have he := hi.comp_hasDerivAt t hd
  simpa [ContinuousLinearMap.mulLeftRight_apply,smul_mul_assoc,mul_smul_comm,mul_assoc] using! he

theorem deriv_cay (hx : HasDerivAt x v t) (h : Regular (x t)) :
    HasDerivAt (fun s => cay (x s)) (resolv (x t) * v * resolv (x t)) t := by
  have hd := deriv_resolv hx h
  convert! (hd.add hd).sub (hasDerivAt_const t (1:A)) using 1
  module

theorem deriv_rotate (hx : HasDerivAt x v t) (h : Regular (x t)) (y : A) :
    HasDerivAt (fun s => rotate (x s) y) (bracket (twirl (x t) v) (rotate (x t) y)) t := by
  convert! ((deriv_cay hx h).mul (hasDerivAt_const t y)).mul (deriv_cay hx.neg h.neg) using 1
  change _ = (_ * y + cay (x t) * 0) * cay (-(x t)) +
    (cay (x t) * y) * (resolv (-(x t)) * (-v) * resolv (-(x t)))
  have h' := cay_resolv h.neg
  rw [neg_neg] at h'
  unfold bracket twirl rotate
  rw [←mul_assoc (cay _ * y * cay _) _ (resolv _),←mul_assoc (cay _ * y * cay _) _ v,mul_assoc _ (cay _) (resolv _),h',
    ←mul_assoc (resolv _ * v * resolv _),←mul_assoc (resolv _ * v * resolv _),
    mul_assoc _ (resolv _) (cay _),resolv_cay h]
  noncomm_ring

end SynchronousBinary.Tsirelson.Response
