import SynchronousBinary.Tsirelson.FlowSectionVaryingMoment

/-! The analytic residual and its derivative on the bounded product.
The derivative is computed by evaluating on each physical frame. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞

variable (J S : lp A ∞ →L[ℝ] lp A ∞)
variable (J₀ S₀ : ∀ j, A j →L[ℝ] A j)
variable (hJ : ∀ x j, J x j = J₀ j (x j)) (hS : ∀ x j, S x j = S₀ j (x j))

def X (z : Z∞ × Z∞ × Z∞) := F.P (z.1 + J z.2.1)
def rhsV (x v g : Z∞) := x - F.mu x - S (F.dmu x v - v) - bracket g (x + S (F.mu x - x))
def rhsG (x v g : Z∞) := F.B x + S (F.C x v + (F.D x g + g))
def residual (z : Z∞ × Z∞ × Z∞) : Z∞ × Z∞ :=
  let x := F.X J z
  let v := F.P z.2.1
  let g := F.P z.2.2
  (z.2.1 - F.P (F.rhsV S x v g),z.2.2 - F.rhsG S x v g)

@[simp] theorem X_zero : F.X J 0 = 0 := by simp [X]
@[simp] theorem residual_zero : F.residual J S 0 = 0 := by
  simp [residual,rhsV,rhsG,bracket,mu,dmu,B,C,D,R,adjoint,block]


variable [∀ j, CompleteSpace (A j)]

section Composition
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [∀ j, CompleteSpace (A j)] [∀ j, StarRing (A j)] in
private theorem clm (L : Z∞ →L[ℝ] Z∞) {f : Z → Z∞} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun z => L (f z)) 0 := (L.analyticAt _).comp hf

omit [∀ j, CompleteSpace (A j)] [∀ j, StarRing (A j)] [∀ j, NormOneClass (A j)] in
private theorem pair (H : Z∞ → Z∞ → Z∞)
    (h : AnalyticAt ℝ (fun z : Z∞ × Z∞ => H z.1 z.2) 0)
    {f g : Z → Z∞} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (f0 : f 0 = 0) (g0 : g 0 = 0) :
    AnalyticAt ℝ (fun z => H (f z) (g z)) 0 := by
  have he : AnalyticAt ℝ (fun z : Z∞ × Z∞ => H z.1 z.2) (f 0,g 0) := by rw [f0,g0]; exact h
  exact he.comp (f := fun z => (f z,g z)) (hf.prod hg)

theorem analytic_residual : AnalyticAt ℝ (F.residual J S) 0 := by
  have ha : AnalyticAt ℝ (fun z : Z∞ × Z∞ × Z∞ => z.1) 0 :=
    (ContinuousLinearMap.fst ℝ Z∞ (Z∞ × Z∞)).analyticAt _
  have hb : AnalyticAt ℝ (fun z : Z∞ × Z∞ × Z∞ => z.2.1) 0 :=
    ((ContinuousLinearMap.fst ℝ Z∞ Z∞).comp (ContinuousLinearMap.snd ℝ Z∞ (Z∞ × Z∞))).analyticAt _
  have hc : AnalyticAt ℝ (fun z : Z∞ × Z∞ × Z∞ => z.2.2) 0 :=
    ((ContinuousLinearMap.snd ℝ Z∞ Z∞).comp (ContinuousLinearMap.snd ℝ Z∞ (Z∞ × Z∞))).analyticAt _
  have hx := clm F.P (ha.add (clm J hb))
  have hv := clm F.P hb
  have hg := clm F.P hc
  have hx' : AnalyticAt ℝ (F.X J) 0 := hx
  have hμ : AnalyticAt ℝ (fun z => F.mu (F.X J z)) 0 :=
    AnalyticAt.comp (g := F.mu) (f := F.X J) (by rw [X_zero]; exact F.analytic_mu) hx'
  have hB : AnalyticAt ℝ (fun z => F.B (F.X J z)) 0 :=
    AnalyticAt.comp (g := F.B) (f := F.X J) (by rw [X_zero]; exact F.analytic_B) hx'
  have hd := pair F.dmu F.analytic_dmu hx' hv (F.X_zero J) (map_zero _)
  have hC := pair F.C F.analytic_C hx' hv (F.X_zero J) (map_zero _)
  have hD := pair F.D F.analytic_D hx' hg (F.X_zero J) (map_zero _)
  have hy := hx'.add (clm S (hμ.sub hx'))
  have hr := ((hx'.sub hμ).sub (clm S (hd.sub hv))).sub ((hg.mul hy).sub (hy.mul hg))
  exact (hb.sub (clm F.P hr)).prod (hc.sub (hB.add (clm S (hC.add (hD.add hg)))))

end Composition

theorem good_X : ∀ᶠ z in 𝓝 (0:Z∞ × Z∞ × Z∞), F.Good (F.X J z) := by
  have ht : Tendsto (F.X J) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (F.X J) := by unfold X; fun_prop
    simpa using hc.tendsto 0
  exact ht.eventually F.good_nhds

include hJ hS

omit [∀ j, CompleteSpace (A j)] in
theorem residual_ev (z : Z∞ × Z∞ × Z∞) (h : F.Good (F.X J z)) (j : ι) :
    ((F.residual J S z).1 j,(F.residual J S z).2 j) =
      (F.F j).residual (J₀ j) (S₀ j) (z.1 j,z.2.1 j,z.2.2 j) := by
  have hx : F.X J z j = (F.F j).X (J₀ j) (z.1 j,z.2.1 j,z.2.2 j) := by
    change (F.F j).P (z.1 j + J z.2.1 j) = _
    rw [hJ]
    rfl
  simp only [residual,Frame.residual,rhsV,rhsG,Frame.rhsV,Frame.rhsG,bracket,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,lp.infty_coeFn_mul,Pi.mul_apply,
    hS,mu_ev F h,dmu_ev F h,B_ev F h,C_ev F h,D_ev F h,hx,P_apply]

omit hJ hS in
private theorem line {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (y : Z) :
    HasDerivAt (fun t : ℝ => t • y) y 0 := by
  simpa using! (hasDerivAt_id' (0:ℝ)).smul_const y

theorem deriv_residual_ev (x v g : Z∞) (j : ι) :
    ((fderiv ℝ (F.residual J S) 0 (x,v,g)).1 j,
      (fderiv ℝ (F.residual J S) 0 (x,v,g)).2 j) =
      (v j,g j - ((1/2:ℝ) • (F.F j).C 0 ((F.F j).P (x j + J₀ j (v j))) +
        S₀ j ((F.F j).C 0 ((F.F j).P (v j))))) := by
  let r := lp.evalCLM ℝ A ∞ j
  let π := r.prodMap r
  let z := (x,v,g)
  let y := (x j,v j,g j)
  have h₁ := (F.analytic_residual J S).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line z) (zero_smul ℝ z).symm
  have h₂ := ((F.F j).analytic_residual (J₀ j) (S₀ j)).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y) (zero_smul ℝ y).symm
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
    simpa using (line z).continuousAt.tendsto
  have e : ((F.F j).residual (J₀ j) (S₀ j) ∘ (fun t : ℝ => t • y)) =ᶠ[𝓝 0]
      π ∘ F.residual J S ∘ (fun t : ℝ => t • z) := by
    filter_upwards [ht.eventually (F.good_X J)] with t h
    exact (F.residual_ev J S J₀ S₀ hJ hS _ h j).symm
  rw [(show fderiv ℝ ((F.F j).residual (J₀ j) (S₀ j)) 0 y =
    _ from (F.F j).deriv_residual _ _ (x j) (v j) (g j))] at h₂
  exact ((π.hasFDerivAt.comp_hasDerivAt 0 h₁).congr_of_eventuallyEq e).unique h₂

end SynchronousBinary.Tsirelson.Response.Flow.Varying
