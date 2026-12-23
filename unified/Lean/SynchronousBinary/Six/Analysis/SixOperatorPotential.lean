import SynchronousBinary.Six.Analysis.SixLogPotential

/-! Imaginary-axis representation of the self-adjoint positive-part trace
using continuous functional calculus on its actual spectrum. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.Potential
open Real Filter Set MeasureTheory
open scoped Real Topology ComplexOrder CStarAlgebra

private def packet (S : Set ℝ) (y : ℝ) : C(S,ℝ) := ⟨fun t=>scalar t.val y, by
  unfold scalar; apply Continuous.div_const; exact (continuous_const.add ((continuous_subtype_val.div_const y).pow 2)).log (fun t=>ne_of_gt (by positivity : 0<1+(t.val/y)^2))⟩
private lemma packet_cont (S : Set ℝ) : ContinuousOn (packet S) (Ioi 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr; apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Ioi (0:ℝ)) × S=>log (1+(z.2.val/z.1.val)^2)/2)
  apply Continuous.div_const; apply Continuous.log
  · exact continuous_const.add (((continuous_subtype_val.comp continuous_snd).div (continuous_subtype_val.comp continuous_fst) (fun z=>z.1.property.ne')).pow 2)
  · intro z; positivity
private lemma packet_integrable (S : Set ℝ) [CompactSpace S] (R : ℝ) (bd : ∀ z : S,|z.val|≤R) : IntegrableOn (packet S) (Ioi 0) := by
  apply (scalar_integral R).1.mono' ((packet_cont S).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards with y; apply (ContinuousMap.norm_le _ (scalar_nonneg R y)).mpr; intro z
  change |scalar z.val y|≤_; rw [abs_of_nonneg (scalar_nonneg _ _)]; exact scalar_le (bd z)

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
def operator (x : A) (y : ℝ) := cfc (fun t=>scalar t y) x
private def eval (x : A) (sa : IsSelfAdjoint x) : C(spectrum ℝ x,ℝ) →L[ℝ] A := ⟨(cfcHom sa).toLinearMap,cfcHom_continuous sa⟩
omit [Nontrivial A] in
private lemma eval_packet (x : A) (sa : IsSelfAdjoint x) (y : ℝ) : eval x sa (packet (spectrum ℝ x) y)=operator x y := by
  have ct : Continuous (fun t : ℝ=>scalar t y) := (((continuous_id.div_const y).pow 2).const_add 1 |>.log (fun t=>ne_of_gt (by positivity : 0<1+(t/y)^2))).div_const 2
  dsimp [operator]; rw [cfc_apply _ _ sa ct.continuousOn]; rfl

/-- The integral exists in norm. It may therefore be paired with any
continuous real-linear functional, not only an invariant trace. -/
theorem operator_integral (x : A) (sa : IsSelfAdjoint x) : IntegrableOn (operator x) (Ioi 0) ∧ (∫ y in Ioi 0,operator x y)=(π/2) • (x⁺+x⁻) := by
  let S := spectrum ℝ x; let L := eval x sa
  have hi := packet_integrable S ‖x‖ (fun z=>spectrum.norm_le_norm_of_mem z.property)
  have ev (y) : L (packet S y)=operator x y := eval_packet x sa y
  have int := L.integrable_comp hi; change IntegrableOn (fun y=>L (packet S y)) (Ioi 0) at int
  refine ⟨(funext ev) ▸ int,?_⟩
  let p : C(S,ℝ) := ⟨fun z=>z.val⁺,by fun_prop⟩
  let m : C(S,ℝ) := ⟨fun z=>z.val⁻,by fun_prop⟩
  have id : (∫ y in Ioi 0,packet S y)=(π/2) • (p+m) := by
    ext z; have v := (ContinuousMap.evalCLM ℝ z).integral_comp_comm hi
    change (∫ y in Ioi 0,scalar z.val y)=(∫ y in Ioi 0,packet S y) z at v
    rw [←v,(scalar_integral _).2]; change π/2*|z.val|=π/2*(z.val⁺+z.val⁻); rw [posPart_add_negPart]
  have pp : L p=x⁺ := by rw [CFC.posPart_def,cfcₙ_eq_cfc,cfc_apply _ _ sa]; rfl
  have mm : L m=x⁻ := by rw [CFC.negPart_def,cfcₙ_eq_cfc,cfc_apply _ _ sa]; rfl
  rw [←show (fun y=>L (packet S y))=operator x from funext ev,L.integral_comp_comm hi,id,map_smul,map_add,pp,mm]

theorem trace_positive (τ : A →L[ℝ] ℝ) (x : A) (sa : IsSelfAdjoint x) :
    τ x⁺=τ x/2+(∫ y in Ioi 0,τ (operator x y))/π := by
  obtain ⟨hi,h⟩ := operator_integral x sa
  rw [τ.integral_comp_comm hi,h,map_smul,map_add,smul_eq_mul]; nth_rw 2 [←CFC.posPart_sub_negPart x sa];
  change τ x⁺=τ (x⁺-x⁻)/2+π/2*(τ x⁺+τ x⁻)/π
  rw [map_sub]; field_simp; ring

/-- The mixed trace combination removes the linear term. The functional need
not be normalized, which is important for a trace summing all path sites. -/
theorem mixed_trace (τ : A →L[ℝ] ℝ) (both left right free : A) (sb : IsSelfAdjoint both) (sl : IsSelfAdjoint left) (sr : IsSelfAdjoint right) (sf : IsSelfAdjoint free)
    (cancel : τ both-τ left-τ right+τ free=0) :
    τ both⁺-τ left⁺-τ right⁺+τ free⁺=(∫ y in Ioi 0,τ (operator both y)-τ (operator left y)-τ (operator right y)+τ (operator free y))/π := by
  have i (x : A) (sa : IsSelfAdjoint x) := τ.integrable_comp (operator_integral x sa).1
  let f (x : A) := fun y : ℝ=>τ (operator x y)
  have d (x z : ℝ→ℝ) (ix : Integrable x (volume.restrict (Ioi 0))) (iz : Integrable z (volume.restrict (Ioi 0))) : (∫ y in Ioi 0,(x-z) y)=(∫ y in Ioi 0,x y)-(∫ y in Ioi 0,z y) := integral_sub ix iz
  have u (x z : ℝ→ℝ) (ix : Integrable x (volume.restrict (Ioi 0))) (iz : Integrable z (volume.restrict (Ioi 0))) : (∫ y in Ioi 0,(x+z) y)=(∫ y in Ioi 0,x y)+(∫ y in Ioi 0,z y) := integral_add ix iz
  change _=(∫ y in Ioi 0,(f both-f left-f right+f free) y)/π
  rw [u _ _ (((i both sb).sub (i left sl)).sub (i right sr)) (i free sf),d _ _ ((i both sb).sub (i left sl)) (i right sr),d _ _ (i both sb) (i left sl),trace_positive τ both sb,trace_positive τ left sl,trace_positive τ right sr,trace_positive τ free sf]
  linear_combination cancel/2

end SynchronousBinary.Six.Path.Potential
