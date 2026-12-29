import SynchronousBinary.Tsirelson.ResponseAnchor
import SynchronousBinary.Tsirelson.ResponseLiftHessian
import SynchronousBinary.Tsirelson.ResponseContrast
import SynchronousBinary.Tsirelson.BandSpectral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Equation (13.3) directly in the analytic section coordinates. The
moving eigenbasis need only converge, and the first variation of the
rescaled Hessian may come from any continuous family of coefficients. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ}

theorem row_trace (v : Family d) (hv : OrthoRows v) (i : Fin d) :
    trace (vecMulVec (v i) (v i)) = 1 := by
  rw [trace_vecMulVec]
  exact (hv i i).trans (if_pos rfl)

theorem row_pairing (v : Family d) (hv : OrthoRows v) (i j : Fin d) :
    trace (vecMulVec (v i) (v i) * vecMulVec (v j) (v j)) = if i = j then 1 else 0 := by
  rw [vecMulVec_mul_vecMulVec,show v i ⬝ᵥ v j = _ from hv i j]
  by_cases he : i = j
  · subst j
    simp [row_trace v hv]
  · simp [he]

def eigVec (v : Family d) (hv : OrthoRows v) (i : Fin d) : V d :=
  ⟨vecMulVec (v i) (v i) - (1/(d:ℝ)) • (1 : Mat d), by
    constructor
    · rw [transpose_sub,transpose_smul,transpose_one]
      congr 1
      ext a b
      simp [vecMulVec_apply,mul_comm]
    · have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
      rw [trace_sub,row_trace v hv,trace_smul,trace_one,Fintype.card_fin,
        smul_eq_mul,div_mul_cancel₀ _ hd,sub_self]⟩

theorem eigVec_val (v : Family d) (hv : OrthoRows v) (i : Fin d) :
    (eigVec v hv i).val = vecMulVec (v i) (v i) - (1/(d:ℝ)) • (1 : Mat d) := rfl

theorem eigVec_gram (v : Family d) (hv : OrthoRows v) (i j : Fin d) :
    dual d (eigVec v hv i) (eigVec v hv j) = centered d i j := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  rw [dual_apply,eigVec_val,eigVec_val,sub_mul,mul_sub,mul_smul_comm,
    mul_one,smul_mul_assoc,one_mul,trace_sub,trace_sub,trace_smul,trace_smul,
    trace_sub,trace_smul,trace_one,Fintype.card_fin,row_trace v hv,row_trace v hv,
    row_pairing v hv]
  simp [centered,hd]

theorem eigVec_sum (hd : 0 < d) (v : Family d) (hv : OrthoRows v) :
    ∑ i, eigVec v hv i = 0 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∑ i, vecMulVec (v i) (v i) = (1:Mat d) := by
    ext i j
    simp only [Matrix.sum_apply,vecMulVec_apply,one_apply]
    exact hv.cols i j
  apply Subtype.ext
  simp only [Submodule.coe_sum,eigVec_val,Finset.sum_sub_distrib,h,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Submodule.coe_zero]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_one_div_cancel hd',one_smul,sub_self]

theorem response_zero (hd : 0 < d) (H : V d →L[ℝ] V d)
    (v : Family d) (hv : OrthoRows v) (i : Fin d) :
    ∑ j, response H (eigVec v hv) i j = 0 := by
  simp only [response,← map_sum,eigVec_sum hd,map_zero]


theorem eigVec_tendsto (v : ℕ → Family d) (hv : ∀ k, OrthoRows (v k))
    (w : Family d) (hw : OrthoRows w) (hl : Tendsto v atTop (𝓝 w)) (i : Fin d) :
    Tendsto (fun k => eigVec (v k) (hv k) i) atTop (𝓝 (eigVec w hw i)) := by
  apply tendsto_subtype_rng.mpr
  have hc : Continuous (fun w : Family d =>
      vecMulVec (w i) (w i) - (1/(d:ℝ)) • (1 : Mat d)) := by
    apply continuous_matrix
    intro a b
    simp only [Matrix.sub_apply,vecMulVec_apply]
    fun_prop
  exact (hc.tendsto w).comp hl

theorem dual_swap (x y : V d) : dual d x y = dual d y x := by
  rw [dual_apply,dual_apply,trace_mul_comm]

theorem hess_symmetry (f : V d → ℝ) (hf : AnalyticAt ℝ f 0) (x y : V d) :
    dual d (hess f 0 x) y = dual d (hess f 0 y) x := by
  rw [dual_apply,dual_apply,hess_pairing,hess_pairing]
  exact (hf.contDiffAt.isSymmSndFDerivAt_of_omega) _ _

section General
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Neumann inversion at the identity. -/
theorem inverse_near_id (ε : ℕ → ℝ) (ht : Tendsto ε atTop (𝓝 0))
    (H : ℕ → W →L[ℝ] W) {H₀ : W →L[ℝ] W} (hH : Tendsto H atTop (𝓝 H₀)) :
    (∀ᶠ k in atTop, IsUnit (1 + ε k • H k)) ∧
    Tendsto (fun k => Ring.inverse (1 + ε k • H k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k => 1 + ε k • H k) atTop (𝓝 1) := by
    simpa using! (ht.smul hH).const_add 1
  have hi : ContinuousAt Ring.inverse (1 : W →L[ℝ] W) :=
    NormedRing.inverse_continuousAt (1:(W →L[ℝ] W)ˣ)
  exact ⟨h.eventually (Units.isOpen.mem_nhds isUnit_one),
    by simpa using! hi.tendsto.comp h⟩

omit [CompleteSpace W] in
theorem inverse_increment (B : W ≃L[ℝ] (W →L[ℝ] ℝ)) (ε : ℝ) (hε : 0 < ε)
    (H : W →L[ℝ] W) (hu : IsUnit (1 + ε • H)) (x y : W) :
    (B x y - B x (Ring.inverse (1 + ε • H) y)) / ε =
      B x (H (Ring.inverse (1 + ε • H) y)) := by
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) y
  change (Ring.inverse (1 + ε • H) y + ε • H (Ring.inverse (1 + ε • H) y)) = y at he
  rw [←map_sub,sub_eq_iff_eq_add'.mpr he.symm,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ hε.ne']

end General

theorem tending_apply {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : ℕ → U →L[ℝ] W} {B : U →L[ℝ] W}
    {x : ℕ → U} {y : U} (h : Tendsto A atTop (𝓝 B)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => A k (x k)) atTop (𝓝 (B y)) := by
  have hc : Continuous (fun z : (U →L[ℝ] W) × U => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (h.prodMk_nhds hx)

theorem response_entries (ε : ℕ → ℝ) (hp : ∀ k, 0 < ε k)
    (ht : Tendsto ε atTop (𝓝 0)) (H : ℕ → V d →L[ℝ] V d)
    {H₀ : V d →L[ℝ] V d} (hH : Tendsto H atTop (𝓝 H₀))
    (v : ℕ → Family d) (hv : ∀ k, OrthoRows (v k)) (w : Family d)
    (hw : OrthoRows w) (hl : Tendsto v atTop (𝓝 w)) (i j : Fin d) :
    Tendsto (fun k =>
        (centered d i j - response (1 + ε k • H k) (eigVec (v k) (hv k)) i j) / ε k)
      atTop (𝓝 (dual d (eigVec w hw i) (H₀ (eigVec w hw j)))) := by
  obtain ⟨hu,hinv⟩ := inverse_near_id ε ht H hH
  have hi := eigVec_tendsto v hv w hw hl i
  have hj := eigVec_tendsto v hv w hw hl j
  have h := tending_apply (((dual d).continuous.tendsto _).comp hi)
    (tending_apply hH (tending_apply hinv hj))
  apply h.congr'
  filter_upwards [hu] with k hk
  unfold response
  rw [←eigVec_gram (v k) (hv k),inverse_increment _ _ (hp k) _ hk]
  rfl

theorem response_limit (hd : 0 < d) (ε : ℕ → ℝ) (hp : ∀ k, 0 < ε k)
    (ht : Tendsto ε atTop (𝓝 0)) (f : V d → ℝ) (hf : AnalyticAt ℝ f 0)
    (H : ℕ → V d →L[ℝ] V d) (hH : Tendsto H atTop (𝓝 (hess f 0)))
    (v : ℕ → Family d) (hv : ∀ k, OrthoRows (v k)) (w : Family d)
    (hw : OrthoRows w) (hl : Tendsto v atTop (𝓝 w)) (i j : Fin d) :
    let D := eigVec w hw i - eigVec w hw j
    Tendsto (fun k => (contrast (centered d) i j -
        contrast (response (1 + ε k • H k) (eigVec (v k) (hv k))) i j) / ε k)
      atTop (𝓝 (dual d (hess f 0 D) D)) := by
  have h := response_entries ε hp ht H hH v hv w hw hl
  have he := ((h i i).add (h j j)).sub ((h i j).const_mul 2)
  let u := eigVec w hw i
  let z := eigVec w hw j
  have eq : dual d (hess f 0 (u-z)) (u-z) =
      dual d u (hess f 0 u) + dual d z (hess f 0 z) - 2*dual d u (hess f 0 z) := by
    rw [dual_swap,map_sub,map_sub]
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    rw [dual_swap z (hess f 0 u),hess_symmetry f hf,dual_swap (hess f 0 z) u]
    ring
  dsimp only
  rw [eq]
  apply he.congr'
  filter_upwards with k
  unfold contrast
  ring

end SynchronousBinary.Tsirelson.Response.Phys
