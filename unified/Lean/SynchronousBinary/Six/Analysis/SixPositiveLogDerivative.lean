import SynchronousBinary.Six.Analysis.SixLogTraceSeries

/-! The real trace of the CFC logarithm has the cyclic derivative at any
strictly positive element, not only in the unit ball around the identity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set Filter
open scoped Real Topology CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

lemma local_radius (x : A) (p : IsStrictlyPositive x) : ∃ c : ℝ,0<c ∧ ‖1-c • x‖<1 := by
  obtain ⟨m,m0,lower⟩ := (CFC.exists_pos_algebraMap_le_iff p.isSelfAdjoint).mpr (fun s hs=>p.spectrum_pos hs)
  let c := (‖x‖+m+1)⁻¹; have c0 : 0<c := inv_pos.mpr (by positivity)
  have cm : c*m≤1 := by dsimp [c]; rw [←div_eq_inv_mul,div_le_one (by positivity)]; linarith only [norm_nonneg x]
  have cx : c*‖x‖≤1 := by dsimp [c]; rw [←div_eq_inv_mul,div_le_one (by positivity)]; linarith only [m0]
  have sc : cfc (fun s : ℝ=>1-c*s) x=1-c • x := by rw [cfc_sub (fun _ : ℝ=>1) (fun t=>c*t) x,cfc_const_one _ _ p.isSelfAdjoint]; exact congrArg (fun z : A=>1-z) (cfc_smul_id (R:=ℝ) c x p.isSelfAdjoint)
  refine ⟨c,c0,lt_of_le_of_lt ?_ (show 1-c*m<1 by linarith only [mul_pos c0 m0])⟩
  rw [←sc]; apply norm_cfc_le (sub_nonneg.mpr cm); intro s hs; have lo := (algebraMap_le_iff_le_spectrum p.isSelfAdjoint).mp lower s hs
  have up := (le_abs_self s).trans (show |s|≤‖x‖ from spectrum.norm_le_norm_of_mem hs); rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left up c0.le).trans cx))]; linarith only [mul_le_mul_of_nonneg_left lo c0.le]

omit [Nontrivial A] in
lemma trace_log_rescale (τ : A →L[ℝ] ℝ) (x : A) (p : IsStrictlyPositive x) (c : ℝ) (c0 : 0<c) : τ (cfc Real.log (c • x))=log c*τ 1+τ (cfc Real.log x) := by
  let f := fun t : ℝ=>c*t
  have sc : cfc f x=c • x := cfc_smul_id (R:=ℝ) c x p.isSelfAdjoint
  have hc : ContinuousOn Real.log (spectrum ℝ x) := Real.continuousOn_log.mono (fun t ht=>(p.spectrum_pos ht).ne')
  have cc : ContinuousOn Real.log (f '' spectrum ℝ x) := Real.continuousOn_log.mono (by rintro y ⟨t,ht,rfl⟩; exact (mul_pos c0 (p.spectrum_pos ht)).ne')
  rw [←sc,←cfc_comp Real.log f x p.isSelfAdjoint cc (continuous_const.mul continuous_id).continuousOn]
  have eq : cfc (Real.log ∘ f) x=cfc (fun t=>log c+log t) x := (cfc_eq_cfc_iff_eqOn p.isSelfAdjoint (cc.comp (continuous_const.mul continuous_id).continuousOn (mapsTo_image _ _)) (continuousOn_const.add hc)).mpr (fun t ht=>Real.log_mul c0.ne' (p.spectrum_pos ht).ne')
  rw [eq,cfc_const_add (log c) Real.log x hc p.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,map_add,map_smul,smul_eq_mul]

/-- Differentiation only requires cyclicity after the trace; the derivative
of `log x` as an operator is not replaced by the false noncommuting rule. -/
theorem positive_deriv (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (x v : ℝ→A) {t : ℝ}
    (dx : ∀ s,HasDerivAt x (v s) s) (cv : ContinuousAt v t) (pos : ∀ᶠ s in 𝓝 t,IsStrictlyPositive (x s)) :
    HasDerivAt (fun s=>τ (cfc Real.log (x s))) (τ ((x t)⁻¹ʳ*v t)) t := by
  have px := pos.self_of_nhds; obtain ⟨c,c0,small⟩ := local_radius (x t) px
  let f := fun s : ℝ=>1-c • x s; let g := fun s : ℝ=> -(c • v s)
  have df (s) : HasDerivAt f (g s) s := by simpa only [f,g,Pi.sub_def,Pi.smul_def,zero_sub] using (hasDerivAt_const s (1:A)).sub ((dx s).const_smul c)
  have cg : ContinuousAt g t := (cv.const_smul c).neg
  let r := (1+‖f t‖)/2; let B := ‖g t‖+1
  have r0 : 0≤r := by dsimp [r]; positivity
  change ‖f t‖<1 at small
  have r1 : r<1 := by dsimp [r]; linarith
  have cap := ((df t).continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖f t‖<r by dsimp [r]; linarith))).and (cg.norm.tendsto.eventually (gt_mem_nhds (show ‖g t‖<B by dsimp [B]; linarith)))
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp cap
  let U := Metric.ball t ε; have mem : t∈U := Metric.mem_ball_self ep
  have h := cumulant_deriv τ cyc f g Metric.isOpen_ball (convex_ball t ε).isPreconnected (fun s _=>df s) r0 r1 (fun _ hs=>(sub hs).1.le) (fun _ hs=>(sub hs).2.le) mem
  have id (s) (ps : IsStrictlyPositive (x s)) (hs : ‖f s‖<1) : τ (cfc Real.log (x s))= -cumulant τ (f s)-log c*τ 1 := by
    have fs : IsSelfAdjoint (f s) := (show IsSelfAdjoint (1:A) from star_one _).sub ((IsSelfAdjoint.all c).smul ps.isSelfAdjoint)
    have e := cfc_log_series τ (f s) fs hs; rw [show 1-f s=c • x s by dsimp [f]; abel,trace_log_rescale τ _ ps c c0] at e; linarith only [e]
  have near : (fun s=>τ (cfc Real.log (x s)))=ᶠ[𝓝 t] (fun s=> -cumulant τ (f s)-log c*τ 1) := (pos.and cap).mono (fun s hs=>id s hs.1 (hs.2.1.trans r1))
  have unit : IsUnit (c • x t) := by rw [Algebra.smul_def]; exact ((IsUnit.mk0 c c0.ne').map (algebraMap ℝ A)).mul px.isUnit
  have inv : (c • x t)⁻¹ʳ * (c • v t)=(x t)⁻¹ʳ*v t := by
    calc _ = (c • x t)⁻¹ʳ*((c • x t)*((x t)⁻¹ʳ*v t)) := by rw [smul_mul_assoc,←mul_assoc (x t),Ring.mul_inverse_cancel _ px.isUnit,one_mul]
         _ = _ := by rw [←mul_assoc,Ring.inverse_mul_cancel _ unit,one_mul]
  have out := (h.neg.sub_const (log c*τ 1)).congr_of_eventuallyEq near
  simpa only [g,show 1-f t=c • x t by dsimp [f]; abel,mul_neg,map_neg,neg_neg,inv] using out

end SynchronousBinary.Six.Path.LogTrace
