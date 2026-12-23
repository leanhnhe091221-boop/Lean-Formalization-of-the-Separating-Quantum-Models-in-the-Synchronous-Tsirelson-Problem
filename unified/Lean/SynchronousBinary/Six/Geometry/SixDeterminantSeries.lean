import SynchronousBinary.Six.Analysis.SixTracialDeterminant

/-! On strict contractions the actual `log Δ(1-z)` equals the negative
trace-power series, also for nonnormal `z`. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Filter Set Metric
open scoped Real Topology CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem determinant_series (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (z : A) (small : ‖z‖<1) :
    determinant τ (1-z)= -cumulant τ z := by
  let ρ := 2/(1+‖z‖); have zp := norm_nonneg z; have den : 0<1+‖z‖ := by positivity
  have ρ1 : 1<ρ := (lt_div_iff₀ den).mpr (by linarith); have ρp : 0<ρ := zero_lt_one.trans ρ1
  let r := ρ*‖z‖; have r0 : 0≤r := mul_nonneg ρp.le zp
  have r1 : r<1 := by dsimp [r,ρ]; rw [div_mul_eq_mul_div,div_lt_one den]; linarith
  let g := fun s : ℝ=>s • z; let f := fun s : ℝ=>1-g s
  have dg (s : ℝ) : HasDerivAt g z s := by simpa only [g,id_eq,one_smul] using (hasDerivAt_id s).smul_const z
  have df (s : ℝ) : HasDerivAt f (-z) s := by simpa only [f,Pi.sub_def,zero_sub] using (hasDerivAt_const s (1:A)).sub (dg s)
  let U := ball (0:ℝ) ρ; have cap (s) (mem : s∈U) : ‖g s‖≤r := by rw [mem_ball,Real.dist_eq,sub_zero] at mem; rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right mem.le zp
  let u := fun s=>determinant τ (f s)+cumulant τ (g s)
  have deriv (s) (mem : s∈U) : HasDerivAt u 0 s := by
    have unit : ∀ᶠ y in 𝓝 s, IsUnit (f y) := (show ∀ᶠ y in 𝓝 s,y∈U from Metric.isOpen_ball.mem_nhds mem).mono (fun y hy=>(Units.oneSub (g y) ((cap _ hy).trans_lt r1)).isUnit)
    have a := determinant_deriv τ cyc herm f (fun _=> -z) df continuousAt_const unit
    have b := cumulant_deriv τ cyc g (fun _=>z) Metric.isOpen_ball (convex_ball (0:ℝ) ρ).isPreconnected (fun y _=>dg y) r0 r1 cap (fun _ _=>le_rfl) mem
    have eq : τ ((f s)⁻¹ʳ*(-z))+τ ((1-g s)⁻¹ʳ*z)=0 := by simp only [f,mul_neg,map_neg,neg_add_cancel]
    exact eq ▸ a.add b
  have at0 : (0:ℝ)∈U := mem_ball_self ρp; have at1 : (1:ℝ)∈U := by simpa only [U,mem_ball,Real.dist_eq,sub_zero,abs_one] using ρ1
  have e := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:ℝ) ρ).isPreconnected (fun s hs=>(deriv s hs).differentiableAt.differentiableWithinAt) (fun s hs=>by rw [(deriv s hs).hasFDerivAt.fderiv]; simp) at1 at0
  have zero : determinant τ 1=0 := by simp [determinant,cfc_apply_one]
  change u 1=u 0 at e; simp only [u,f,g,one_smul,zero_smul,sub_zero,zero] at e
  have nil : cumulant τ 0=0 := by simp [cumulant]
  rw [nil,add_zero] at e; linarith only [e]

end SynchronousBinary.Six.Path.LogTrace
