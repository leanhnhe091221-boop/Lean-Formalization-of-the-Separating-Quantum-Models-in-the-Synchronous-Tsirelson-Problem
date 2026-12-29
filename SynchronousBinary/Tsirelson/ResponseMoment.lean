import SynchronousBinary.Tsirelson.ResponseCayley

/-! Lemma 7.2. Exact partial-trace identities for the initial section in
the Cayley chart, and restoration of the missing component in the gauge ODE. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology
set_option maxHeartbeats 800000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

omit [NormedAlgebra ℝ A] [StarRing A] in
theorem bracket_flip (x y : A) : bracket x y = -bracket y x := by unfold bracket; abel

omit [NormedAlgebra ℝ A] in
theorem star_bracket (x y : A) : star (bracket x y) = bracket (star y) (star x) := by
  simp [bracket]

namespace Frame
variable (F : Frame A)

def Good (x : A) : Prop := ∀ i, Regular (F.T i x)
def block (x : A) (i : Fin 4) := rotate (F.T i x) (F.s i)
def mu (x : A) := ∑ i, F.w i • (F.block x i - F.s i)
def R (x v : A) (i : Fin 4) := twirl (F.T i x) (F.T i v)
def dmu (x v : A) := ∑ i, F.w i • bracket (F.R x v i) (F.block x i)
def B (x : A) := ∑ i, F.w i • F.U i (twirl (F.T i x) (F.s i) - F.s i)
def adjoint (x : A) (Y : Fin 4 → A) := ∑ i, F.w i • F.U i
    (twirl (F.T i x) (bracket (rotate (-F.T i x) (Y i)) (F.s i)))
def C (x v : A) := F.adjoint x (F.R x v)
def D (x g : A) := F.adjoint x (fun _ => g)

@[simp] theorem good_zero : F.Good 0 := by intro i; simp
@[simp] theorem block_zero (i : Fin 4) : F.block 0 i = F.s i := by simp [block]
@[simp] theorem mu_zero : F.mu 0 = 0 := by simp [mu]
@[simp] theorem R_zero (v : A) (i : Fin 4) : F.R 0 v i = F.T i v := by simp [R]
@[simp] theorem dmu_zero (v : A) : F.dmu 0 v = v - F.E v := by
  unfold dmu
  simpa only [R_zero,block_zero] using F.lift v
@[simp] theorem B_zero : F.B 0 = 0 := by simp [B]
@[simp] theorem C_zero : F.C 0 0 = 0 := by simp [C,adjoint,bracket]
@[simp] theorem D_zero (g : A) : F.D 0 g = F.E g - g := by
  unfold D adjoint
  simpa only [map_zero,neg_zero,rotate_zero,twirl_zero] using F.dual g

theorem E_B (x : A) : F.E (F.B x) = 0 := by simp [B,map_sum,F.E_U]
theorem E_adjoint (x : A) (Y : Fin 4 → A) : F.E (F.adjoint x Y) = 0 := by
  simp [adjoint,map_sum,F.E_U]

theorem E_br_right (x y : A) : F.E (bracket x (F.E y)) = bracket (F.E x) (F.E y) := by
  rw [bracket_flip,map_neg,F.E_br,←bracket_flip]

theorem E_weighted_bracket (x : A) (f : Fin 4 → A) :
    F.E (bracket x (∑ i, F.w i • F.U i (f i))) =
      ∑ i, F.w i • F.E (bracket (F.T i x) (f i)) := by
  simp_rw [F.adj]
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub,map_sum,map_smul]

theorem E_mu {x : A} (h : F.Good x) : F.E (F.mu x) = F.E (bracket x (F.B x)) := by
  rw [B,F.E_weighted_bracket]
  have he (i : Fin 4) : F.E (bracket (F.T i x) (twirl (F.T i x) (F.s i) - F.s i)) =
      F.E (F.block x i - F.s i) := by
    have hh (a b c : A) : bracket a (b-c) = bracket a b - bracket a c := by
      unfold bracket
      noncomm_ring
    rw [hh,←rotate_sub (h i),map_sub,bracket_flip _ (F.s i),map_neg,F.E_s,neg_zero,sub_zero]
    rfl
  simp only [he,mu,map_sum,map_smul]

theorem E_adjoint_br {x : A} (h : F.Good x) (Y : Fin 4 → A) :
    ∑ i, F.w i • F.E (bracket (Y i) (F.block x i)) = F.E (bracket x (F.adjoint x Y)) := by
  rw [adjoint,F.E_weighted_bracket]
  refine Finset.sum_congr rfl fun i _ => congrArg (F.w i • ·) ?_
  rw [block,bracket_rotate (h i),← rotate_sub (h i),map_sub,bracket_flip _ (F.s i),
    map_neg,F.E_s,neg_zero,sub_zero]

theorem E_dmu {x : A} (h : F.Good x) (v : A) :
    F.E (F.dmu x v) = F.E (bracket x (F.C x v)) := by
  simp only [dmu,C,map_sum,map_smul,F.E_adjoint_br h]

theorem E_group {x : A} (h : F.Good x) (g : A) :
    F.E (bracket g (F.mu x)) = F.E (bracket x (F.D x g)) := by
  rw [D,←F.E_adjoint_br h,mu]
  have hw (f : Fin 4 → A) : bracket g (∑ i, F.w i • f i) =
      ∑ i, F.w i • bracket g (f i) := by
    simp only [bracket,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      ←Finset.sum_sub_distrib,←smul_sub]
  have hh (a b c : A) : bracket a (b-c) = bracket a b - bracket a c := by
    unfold bracket; noncomm_ring
  rw [hw,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,hh,map_sub,bracket_flip _ (F.s i),map_neg,F.E_s,neg_zero,sub_zero]

/-- The equation for G implies the full partial trace of the velocity identity. -/
theorem complete_equation {x v g : A} {t : ℝ} (h : F.Good x) (hx : F.E x = 0)
    (hv : F.E v = 0) (hg : g = F.B x + t • (F.C x v + (F.D x g + g)))
    (r : A) (hr : r = x - F.mu x - t • (F.dmu x v - v) -
      bracket g (x + t • (F.mu x - x)))
    (hp : v = r - F.E r) :
    F.mu x - x + (v + t • (F.dmu x v - v)) +
      bracket g (x + t • (F.mu x - x)) = 0 := by
  have e (a b c : A) : bracket a (b + t • c) = bracket a b + t • bracket a c := by
    simp only [bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
    abel
  have d (a b c : A) : bracket a (b-c) = bracket a b - bracket a c := by
    unfold bracket; noncomm_ring
  have hge := congrArg (fun z => F.E (bracket x z)) hg
  rw [e,map_add,map_smul] at hge
  have ha (a b c : A) : bracket a (b+c) = bracket a b + bracket a c := by
    unfold bracket; noncomm_ring
  rw [ha,ha,map_add,map_add,smul_add,smul_add] at hge
  have he : F.E r = 0 := by
    rw [hr,e,d,bracket_flip g x,map_sub,map_sub,map_sub,map_add,map_smul,map_smul,map_sub,
      map_sub,map_neg,F.E_mu h,F.E_dmu h,F.E_group h,hx,hv,sub_zero,sub_neg_eq_add,
      smul_add]
    conv_lhs => arg 2; arg 1; arg 1; rw [hge]
    abel
  rw [he,sub_zero,hr] at hp
  conv_lhs => arg 1; arg 2; arg 1; rw [hp]
  abel

variable [CompleteSpace A]

theorem good_nhds : ∀ᶠ x in 𝓝 (0:A), F.Good x := by
  refine eventually_all.mpr fun i => ?_
  have ht : Tendsto (F.T i) (𝓝 (0:A)) (𝓝 0) := by simpa using (F.T i).continuous.tendsto 0
  exact ht.eventually regular_nhds

theorem deriv_mu {x : ℝ → A} {t : ℝ} {v : A} (hx : HasDerivAt x v t) (h : F.Good (x t)) :
    HasDerivAt (fun r => F.mu (x r)) (F.dmu (x t) v) t := by
  unfold mu dmu
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd := deriv_rotate ((F.T i).hasFDerivAt.comp_hasDerivAt t hx) (h i) (F.s i)
  simpa only [sub_zero] using! ((hd.sub (hasDerivAt_const t (F.s i))).const_smul (F.w i))

end Frame
end SynchronousBinary.Tsirelson.Response
