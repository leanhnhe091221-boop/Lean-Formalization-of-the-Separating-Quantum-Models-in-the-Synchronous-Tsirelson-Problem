import SynchronousBinary.Six.Analysis.SixLogarithmicDerivative

/-! Identification of the local trace-power series with the real CFC
logarithm. Rescaling by a positive scalar adds only the corresponding
scalar logarithm times the trace of the identity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set Filter
open scoped Real Topology CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

lemma cfc_log_series (τ : A →L[ℝ] ℝ) (v : A) (sa : IsSelfAdjoint v) (small : ‖v‖<1) :
    τ (cfc Real.log (1-v))= -cumulant τ v := by
  let S := spectrum ℝ v; let h := cfcHom (R:=ℝ) sa
  let L : C(S,ℝ) →L[ℝ] A := ⟨h.toLinearMap,cfcHom_continuous sa⟩
  let p : C(S,ℝ) := (ContinuousMap.id ℝ).restrict S
  let g (n : ℕ) : C(S,ℝ) := ((n:ℝ)+1)⁻¹ • p^(n+1)
  have bd (z : S) : |z.val|≤‖v‖ := spectrum.norm_le_norm_of_mem z.property
  have nz (z : S) : 0<1-z.val := sub_pos.mpr ((le_abs_self _).trans (bd z) |>.trans_lt small)
  let f : C(S,ℝ) := ⟨fun z=> -log (1-z.val),((continuous_const.sub continuous_subtype_val).log (fun z=>(nz z).ne')).neg⟩
  have sm : Summable g := by
    apply (summable_geometric_of_lt_one (norm_nonneg _) small).of_norm_bounded; intro n; apply (ContinuousMap.norm_le _ (pow_nonneg (norm_nonneg _) _)).mpr; intro z
    change |((n:ℝ)+1)⁻¹*z.val^(n+1)|≤_; rw [abs_mul,abs_inv,abs_of_pos (by positivity : 0<(n:ℝ)+1),abs_pow]
    have inv1 : ((n:ℝ)+1)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) inv1).trans ((pow_le_pow_left₀ (abs_nonneg _) (bd z) _).trans (pow_le_pow_of_le_one (norm_nonneg _) small.le (Nat.le_succ n)))
  have total : ∑' n,g n=f := by
    ext z; have h' := (ContinuousMap.evalCLM ℝ z).map_tsum sm
    change (∑' n,g n) z=∑' n : ℕ,((n:ℝ)+1)⁻¹*z.val^(n+1) at h'
    rw [h']; simp_rw [←div_eq_inv_mul]; exact (Real.hasSum_pow_div_log_of_abs_lt_one ((bd z).trans_lt small)).tsum_eq
  have P : h p=v := cfcHom_id sa
  have F : L f= -cfc Real.log (1-v) := by
    let e : ℝ→ℝ := fun t=>1-t
    have ee : cfc e v=1-v := by rw [show e=(fun t : ℝ=>1-id t) from rfl,cfc_sub _ _ v,cfc_const_one _ _ sa,cfc_id _ _ sa]
    have logct : ContinuousOn Real.log (e '' S) := Real.continuousOn_log.mono (by rintro y ⟨x,hx,rfl⟩; exact (nz ⟨x,hx⟩).ne')
    rw [←ee,←cfc_comp Real.log e v sa logct (continuous_const.sub continuous_id).continuousOn,←cfc_neg _ v]
    have hf : ContinuousOn (fun x : ℝ=> -(Real.log ∘ e) x) S := (logct.comp (continuous_const.sub continuous_id).continuousOn (mapsTo_image _ _)).neg
    rw [cfc_apply (fun x : ℝ=> -(Real.log ∘ e) x) v sa hf]; rfl
  have calc' := (τ.comp L).map_tsum sm; rw [total] at calc'
  have eq (n) : (τ.comp L) (g n)=τ (v^(n+1))/((n:ℝ)+1) := by change τ (h (((n:ℝ)+1)⁻¹ • p^(n+1)))=_; rw [map_smul,map_pow,P,map_smul,smul_eq_mul,div_eq_inv_mul]
  simp only [ContinuousLinearMap.comp_apply,F,map_neg] at calc'
  change _= -(∑' n : ℕ,τ (v^(n+1))/((n:ℝ)+1)); rw [←show (∑' n,(τ.comp L) (g n))=_ from tsum_congr eq]; exact neg_eq_iff_eq_neg.mp calc'

end SynchronousBinary.Six.Path.LogTrace
