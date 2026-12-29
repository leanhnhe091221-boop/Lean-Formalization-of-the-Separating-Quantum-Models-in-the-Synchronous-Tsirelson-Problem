import SynchronousBinary.Tsirelson.SmoothTracePrimitive
import SynchronousBinary.Tsirelson.ResponsePhysical
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Analyticity of the inverse grid on real symmetric matrices near a
scalar anchor. No simplicity assumption is needed at the scalar matrix. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open Matrix Filter Topology Band
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {β c : ℝ}

open scoped Matrix.Norms.L2Operator in
theorem continuous_mat {E : Type*} [TopologicalSpace E] {A : E → Mat d}
    (ha : Continuous A) (hs : ∀ e, IsSelfAdjoint (A e)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun e => cfc f (A e)) := by
  exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem ha hs hf.continuousOn

theorem G_continuous (μ β : ℝ) : Continuous (G μ β) := by
  unfold G Threshold.rad
  fun_prop

theorem G_eq_of_pos (hb : 0 < β) (hc : 0 < 1-4*β*c) :
    G 0 β c - β * (G 0 β c * G 0 β c) = c := by
  unfold G Threshold.rad
  rw [sub_zero]
  field_simp
  nlinarith [Real.sq_sqrt hc.le]

theorem G_matrix_eq {A : Mat d} (ha : IsSelfAdjoint A) (hb : 0 < β)
    (h : ∀ x ∈ spectrum ℝ A, 0 < 1-4*β*x) :
    cfc (G 0 β) A - β • (cfc (G 0 β) A * cfc (G 0 β) A) = A := by
  have hg := G_continuous 0 β
  erw [← cfc_mul _ _ _ hg.continuousOn hg.continuousOn,
    ← cfc_const_mul _ _ _ (hg.mul hg).continuousOn,← cfc_sub _ _ _ hg.continuousOn
      (continuous_const.mul (hg.mul hg)).continuousOn]
  exact (cfc_congr (g := id) (fun x hx => G_eq_of_pos hb (h x hx))).trans (cfc_id ℝ A ha)

open scoped Matrix.Norms.Frobenius

theorem positive_near_scalar (d : ℕ) (hc : 0 < 1 - 4*β*c) :
    ∀ᶠ A : Mat d in 𝓝 (c • (1 : Mat d)), ∀ x ∈ spectrum ℝ A, 0 < 1-4*β*x := by
  let U : Set ℝ := {x | 0 < 1-4*β*x}
  have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hm : spectrum ℝ (c • (1:Mat d)) ⊆ U := by
    intro t ht
    have he : t = c := by
      by_contra hn
      rw [← Algebra.algebraMap_eq_smul_one,spectrum.mem_iff,←map_sub] at ht
      exact ht ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _)
    exact he.symm ▸ hc
  have ht := (upperHemicontinuous_spectrum ℝ (Mat d)).upperHemicontinuousAt (c • (1 : Mat d))
    U (ho.mem_nhdsSet.mpr hm)
  exact ht.mono fun _ h => ho.mem_nhdsSet.mp h

theorem quadratic_inverse (d : ℕ) (t : ℝ) :
    ∃ g : Mat d → Mat d, AnalyticAt ℝ g 0 ∧
      ∀ᶠ H in 𝓝 (0:Mat d), g (H - t • (H*H)) = H := by
  let F (X : Mat d) := X - t • (X*X)
  have ha : AnalyticAt ℝ F 0 := by
    unfold F
    fun_prop
  have hz : F 0 = 0 := by simp [F]
  have hd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (Mat d)) : Mat d →L[ℝ] Mat d) 0 := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) (0:Mat d)
    convert hi.sub ((hi.mul' hi).const_smul t) using 1
    all_goals first | rfl | (ext; simp)
  obtain ⟨g,_,hg,_,hi,_⟩ := Response.inverse_zero F _ ha hz hd
  exact ⟨g,hg,hi⟩

theorem quadratic_centering {X A : Mat d} {w r : ℝ} (hr : r = 1-2*β*w) (hn : r ≠ 0)
    (hw : w - β*(w*w) = c) (hx : X - β • (X*X) = A) :
    X - w • 1 - (β/r) • ((X - w • 1)*(X - w • 1)) = r⁻¹ • (A - c • 1) := by
  have h : r • (X - w • 1 - (β/r) • ((X - w • 1)*(X - w • 1))) = A - c • 1 := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hn,← hx,← hw,hr]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
    module
  rw [←h,inv_smul_smul₀ hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}

theorem analytic_shift {A : E → Mat d} (ha : AnalyticAt ℝ A e)
    (hcont : Continuous A) (hs : ∀ x, IsSelfAdjoint (A x))
    (he : A e = c • (1:Mat d)) (hb : 0 < β) (hc : 0 < 1-4*β*c) :
    AnalyticAt ℝ (fun x => cfc (G 0 β) (A x)) e := by
  let w := G 0 β c
  let r := 1-2*β*w
  have hr : r = Real.sqrt (1-4*β*c) := by
    unfold r w G Threshold.rad
    rw [sub_zero,mul_div_cancel₀ _ (by positivity : 2*β ≠ 0)]
    ring
  have hn : r ≠ 0 := hr.symm ▸ (Real.sqrt_pos.mpr hc).ne'
  let X := fun x => cfc (G 0 β) (A x)
  let Y := fun x => r⁻¹ • (A x - c • (1:Mat d))
  have hX : Continuous X := continuous_mat hcont hs (G_continuous _ _)
  have heX : X e = w • (1:Mat d) := by
    unfold X w
    rw [he,←Algebra.algebraMap_eq_smul_one,cfc_algebraMap,Algebra.algebraMap_eq_smul_one]
  have hzero : Tendsto (fun x => X x - w • (1:Mat d)) (𝓝 e) (𝓝 0) := by
    simpa only [heX,sub_self] using (hX.tendsto e).sub_const (w • (1:Mat d))
  have hY : AnalyticAt ℝ Y e := by unfold Y;fun_prop
  obtain ⟨g,hg,hi⟩ := quadratic_inverse d (β/r)
  have hg' : AnalyticAt ℝ g (Y e) := by simpa [Y,he] using hg
  have ht := (hg'.comp hY).add (analyticAt_const (v := w • (1:Mat d)))
  apply ht.congr
  have hA : Tendsto A (𝓝 e) (𝓝 (c • (1:Mat d))) := he ▸ hcont.tendsto e
  filter_upwards [hA.eventually (positive_near_scalar d hc),hzero.eventually hi]
    with x hx hi'
  have hqx := G_matrix_eq (hs x) hb hx
  rw [quadratic_centering (w:=w) (r:=r) rfl hn (G_eq_of_pos hb hc) hqx] at hi'
  change g (Y x) + w • (1:Mat d) = X x
  exact eq_sub_iff_add_eq.mp hi'

theorem shifted_G (μ β : ℝ) {A : Mat d} (hs : IsSelfAdjoint A) :
    cfc (G μ β) A = cfc (G 0 β) (A - μ • 1) := by
  have he : G μ β = G 0 β ∘ (fun t => t - μ) := by
    ext t; simp [G,Threshold.rad]
  erw [he,cfc_comp _ _ _ hs (G_continuous _ _).continuousOn (by fun_prop),
    cfc_sub id (fun _ => μ) A,cfc_id ℝ _ hs,cfc_const _ _ hs,Algebra.algebraMap_eq_smul_one]

theorem analytic_G {A : E → Mat d} {m : E → ℝ}
    (ha : AnalyticAt ℝ A e) (hm : AnalyticAt ℝ m e)
    (hcont : Continuous A) (hm' : Continuous m) (hs : ∀ x, IsSelfAdjoint (A x))
    (he : A e = c • (1:Mat d)) (hb : 0 < β) (hc : 0 < 1-4*β*(c-m e)) :
    AnalyticAt ℝ (fun x => cfc (G (m x) β) (A x)) e := by
  have h : AnalyticAt ℝ (fun x => cfc (G 0 β) (A x - m x • (1:Mat d))) e := by
    apply analytic_shift (A := fun x => A x - m x • (1:Mat d)) _ _ _ _ hb hc
    · fun_prop
    · fun_prop
    · intro x
      exact (hs x).sub (by simp [IsSelfAdjoint])
    · rw [he,sub_smul]
  exact h.congr (Eventually.of_forall fun x => (shifted_G _ _ (hs x)).symm)

theorem analytic_sqrt {f : E → ℝ} (hf : AnalyticAt ℝ f e) (hp : 0 < f e) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) e := by
  have hs : AnalyticAt ℝ Real.sqrt (f e) := by
    have hid : AnalyticAt ℝ id (f e) := analyticAt_id
    have ha : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log t * (1/2))) (f e) :=
      ((hid.log hp).mul analyticAt_const).rexp'
    apply ha.congr
    filter_upwards [lt_mem_nhds hp] with t ht
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]
  exact hs.comp hf
theorem primitive_eval (μ β : ℝ) {A : Mat d} (hs : IsSelfAdjoint A) :
    cfc (primitive μ β) A =
      (A - μ • 1) * cfc (G μ β) A - (1/2:ℝ) • (cfc (G μ β) A)^2 +
        (β/3) • (cfc (G μ β) A)^3 - core μ β 0 • 1 := by
  have hg := G_continuous μ β
  have he : primitive μ β = (fun t => (t-μ) * G μ β t - (1/2)*(G μ β t)^2 +
      (β/3)*(G μ β t)^3 - core μ β 0) := by
    ext t; rw [primitive,core]; ring
  rw [he]
  erw [cfc_sub _ _ A (by fun_prop),cfc_add (a := A) _ _ (by fun_prop) (by fun_prop),
    cfc_sub _ _ A (by fun_prop) (by fun_prop),cfc_mul _ _ A (by fun_prop) hg.continuousOn,
    cfc_sub id _ A,cfc_id ℝ A hs,cfc_const _ _ hs,cfc_const _ _ hs,
    cfc_const_mul _ _ A (by fun_prop),cfc_const_mul _ _ A (by fun_prop),
    cfc_pow _ _ _ hg.continuousOn,cfc_pow _ _ _ hg.continuousOn]
  simp only [Algebra.algebraMap_eq_smul_one]

theorem analytic_core_zero {m : E → ℝ} (hm : AnalyticAt ℝ m e)
    (hp : 0 < 1-4*β*(0-m e)) :
    AnalyticAt ℝ (fun x => core (m x) β 0) e := by
  have hr : AnalyticAt ℝ (fun x => Threshold.rad (m x) β 0) e := by
    unfold Threshold.rad
    exact analytic_sqrt (by fun_prop) hp
  have hg : AnalyticAt ℝ (fun x => G (m x) β 0) e := by
    unfold G
    exact (analyticAt_const.sub hr).div_const
  unfold core
  fun_prop

theorem analytic_primitive {A : E → Mat d} {m : E → ℝ}
    (ha : AnalyticAt ℝ A e) (hm : AnalyticAt ℝ m e)
    (hcont : Continuous A) (hm' : Continuous m) (hs : ∀ x, IsSelfAdjoint (A x))
    (he : A e = c • (1:Mat d)) (hb : 0 < β) (hc : 0 < 1-4*β*(c-m e))
    (hp : 0 < 1-4*β*(0-m e)) :
    AnalyticAt ℝ (fun x => cfc (primitive (m x) β) (A x)) e := by
  have hg := analytic_G ha hm hcont hm' hs he hb hc
  have hf := analytic_core_zero hm hp
  simp only [primitive_eval _ _ (hs _)]
  fun_prop

end SynchronousBinary.Tsirelson.SmoothTrace
