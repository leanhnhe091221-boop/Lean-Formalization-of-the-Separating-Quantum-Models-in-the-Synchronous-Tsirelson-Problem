import SynchronousBinary.Tsirelson.ContrastPhysical
import SynchronousBinary.Tsirelson.BandKernel

/-! Explicit solution of (14.1). The unknown α occurs affinely, and the
coefficient of α stays away from zero in the limit. -/
noncomputable section
set_option maxHeartbeats 850000
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

structure Param where
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  r₄ : ℝ
  α : ℝ

namespace Param
variable (z : Param)
def lam := lamPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α
def nu := nuPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α
def p := pPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α
def q := qPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α
def h := hPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α

def K (n : ℕ) := Response.multiplier (bPhys n) z.lam z.nu z.p z.q z.h
  (DPhys n) (TPhys n) (RPhys n)
def Hess (n : ℕ) := chainHessian (bPhys n) z.lam z.nu z.p z.q z.h
  (DPhys n) (TPhys n) (RPhys n)
end Param

def chooseParam (b α : ℝ) : Param :=
  ⟨1+(-b/2),1-(-b/2),1/3+5*b/24,1/3-5*b/24,α⟩

def equation (b η α : ℝ) : ℝ :=
  (chooseParam b α).lam + (chooseParam b α).nu - 2 * η * (chooseParam b α).lam

def slope (b η : ℝ) := equation b η 1 - equation b η 0

def solve (b η : ℝ) := -(equation b η 0) / slope b η

def selected (b η : ℝ) := chooseParam b (solve b η)

theorem equation_affine (b η α : ℝ) :
    equation b η α = equation b η 0 + α * slope b η := by
  simp only [slope,equation,chooseParam,Param.lam,Param.nu,lamPhys_eq,nuPhys_eq,c₀Phys_eq]
  ring

theorem selected_eq {b η : ℝ} (hs : slope b η ≠ 0) (hl : (selected b η).lam ≠ 0) :
    ((selected b η).lam + (selected b η).nu)/(2 * (selected b η).lam) = η := by
  have h : equation b η (solve b η) = 0 := by
    rw [equation_affine,solve,div_mul_cancel₀ _ hs,add_neg_cancel]
  apply (div_eq_iff (mul_ne_zero (by norm_num) hl)).mpr
  unfold equation at h
  unfold selected
  linarith

theorem continuous_eqn (α : ℝ) : Continuous fun z : ℝ × ℝ => equation z.1 z.2 α := by
  simp only [equation,chooseParam,Param.lam,Param.nu,lamPhys_eq,nuPhys_eq,c₀Phys_eq]
  fun_prop

theorem solve_limit {b η : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k => solve (b k) (η k)) atTop (𝓝 (-4/9)) ∧
    ∀ᶠ k in atTop, slope (b k) (η k) ≠ 0 := by
  have he (α : ℝ) : Tendsto (fun k => equation (b k) (η k) α) atTop (𝓝 (equation 0 0 α)) :=
    by simpa only [Function.comp_def] using ((continuous_eqn α).tendsto (0,0)).comp (hb.prodMk_nhds hη)
  have h₁ : slope 0 0 ≠ 0 := by
    simp only [slope,equation,chooseParam,Param.lam,Param.nu,lamPhys_eq,nuPhys_eq,c₀Phys_eq]; norm_num
  have h₂ : solve 0 0 = -4/9 := by
    simp only [solve,slope,equation,chooseParam,Param.lam,Param.nu,lamPhys_eq,nuPhys_eq,c₀Phys_eq]; norm_num
  have ht : Tendsto (fun k => slope (b k) (η k)) atTop (𝓝 (slope 0 0)) := (he 1).sub (he 0)
  rw [← h₂]
  exact ⟨(he 0).neg.div ht h₁,ht.eventually_ne h₁⟩


structure ParameterLimit (b η : ℕ → ℝ) (Z : ℕ → Param) : Prop where
  lam : Tendsto (fun k => (Z k).lam) atTop (𝓝 (4/27))
  exact_eq : ∀ᶠ k in atTop, 0 < (Z k).lam ∧
    ((Z k).lam + (Z k).nu) / (2 * (Z k).lam) = η k ∧ (Z k).r₁ ≠ (Z k).r₂
  p : Tendsto (fun k => (Z k).p / (b k * (Z k).lam)) atTop (𝓝 (1/2))
  q : Tendsto (fun k => (Z k).q / (b k * (Z k).lam)) atTop (𝓝 (5/4))
  h : Tendsto (fun k => (Z k).h / ((b k)^2 * (Z k).lam)) atTop (𝓝 (5/16))

theorem parameters {b η : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hp : ∀ k, 0 < b k) :
    ParameterLimit b η (fun k => selected (b k) (η k)) := by
  let α k := solve (b k) (η k)
  obtain ⟨ha,hs⟩ := solve_limit hb hη
  have hcomp (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (b k,α k)) atTop (𝓝 (f (0,-4/9))) :=
    (hf.tendsto _).comp (hb.prodMk_nhds ha)
  have hl : Tendsto (fun k => (selected (b k) (η k)).lam) atTop (𝓝 (4/27)) := by
    have hnum : (chooseParam 0 (-4/9)).lam = 4/27 := by
      simp only [chooseParam,Param.lam,lamPhys_eq,c₀Phys_eq]; norm_num
    rw [← hnum]
    exact hcomp (fun z => (chooseParam z.1 z.2).lam) (by
      simp only [chooseParam,Param.lam,lamPhys_eq,c₀Phys_eq]; fun_prop)
  refine ⟨hl,?_,?_,?_,?_⟩
  · filter_upwards [hs,hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 4/27))] with k hk h
    refine ⟨h,selected_eq hk (ne_of_gt h),?_⟩
    change 1+(-b k/2) ≠ 1-(-b k/2)
    linarith [hp k]
  · have h := (ha.div_const (-6)).div hl (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards with k
    simp only [Pi.div_apply,selected,chooseParam,Param.p,pPhys_eq]
    rw [div_mul_eq_div_div]; congr 1
    field_simp [(hp k).ne']
    ring
  · have hq := hcomp (fun z => (z.2 + 2 * (1/3-1) * ((-z.1/2)^2-1)) * (5/24)) (by fun_prop)
    have h := hq.div hl (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards with k
    simp only [Pi.div_apply,α,selected,chooseParam,Param.q,qPhys_eq]
    rw [div_mul_eq_div_div]; congr 1
    field_simp [(hp k).ne']
    ring
  · have h := (ha.mul_const (-5/48)).div hl (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards with k
    simp only [Pi.div_apply,selected,chooseParam,Param.h,hPhys_eq]
    rw [div_mul_eq_div_div]; congr 1
    field_simp [(hp k).ne']
    ring


def dim (m : ℕ) := 2*(2*m)+1

def scale (L : ℝ) (m : ℕ) := (⌊(dim m : ℝ) / L⌋₊ : ℝ) + 1/4

theorem scale_pos (L : ℝ) (m : ℕ) : 0 < scale L m := by unfold scale; positivity

theorem dim_top : Tendsto (fun m => (dim m : ℝ)) atTop atTop := by
  have h : Tendsto dim atTop atTop := tendsto_atTop_mono (f := id)
    (fun i => by simp only [dim,id]; omega) tendsto_id
  exact tendsto_natCast_atTop_atTop.comp h

theorem bPhys_zero : Tendsto (fun m => bPhys (2*m)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop dim_top

theorem scale_ratio {L : ℝ} (hl : 0 < L) :
    Tendsto (fun m => scale L m / (dim m : ℝ)) atTop (𝓝 (1/L)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show (0:ℝ) ≤ 1/L by positivity)).comp dim_top
  have h' := (tendsto_const_nhds (x := (1:ℝ)/4)).div_atTop dim_top
  simpa only [scale,add_div,Function.comp_apply,div_mul_eq_mul_div,one_mul,add_zero] using h.add h'

theorem scale_inv {L : ℝ} (hl : 0 < L) :
    Tendsto (fun m => 1 / scale L m) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop dim_top
  have h' := h.div (scale_ratio hl) (by positivity)
  simp only [zero_div] at h'
  apply h'.congr'
  filter_upwards with m
  have hD : (dim m : ℝ) ≠ 0 := by unfold dim; positivity
  rw [Pi.div_apply,div_div_div_cancel_right₀ hD]

theorem physical_parameters {L : ℝ} (hl : 0 < L) :
    ParameterLimit (fun m => bPhys (2*m)) (fun m => 1/scale L m)
      (fun m => selected (bPhys (2*m)) (1/scale L m)) :=
  parameters bPhys_zero (scale_inv hl) fun _ => bPhys_pos _

end SynchronousBinary.Tsirelson.Band

