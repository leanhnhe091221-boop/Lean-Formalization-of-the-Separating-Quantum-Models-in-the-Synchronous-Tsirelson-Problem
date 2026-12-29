import SynchronousBinary.Tsirelson.ContrastLagrange
import SynchronousBinary.Tsirelson.ResponsePhysical
import SynchronousBinary.Tsirelson.PhysicalSection

/-! The real analytic section and the two derivatives in the physical
summation coordinates used for the response calculation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

structure Section (n : ℕ) (L : Fin 4 → V (2*n+1) → Mat (2*n+1)) : Prop where
  h0 : ∀ i, L i 0 = sPhys n i
  ha : ∀ i, AnalyticAt ℝ (L i) 0
  he : ∀ᶠ x in 𝓝 0, (∀ i, (L i x)ᵀ = L i x ∧ L i x * L i x = 1) ∧
    ∑ i, L i x = bPhys n • 1 + x.val

theorem Section.nonempty (n : ℕ) : ∃ L, Section n L := by
  obtain ⟨l,h₀,ha,he⟩ := Physical.real_section n
  let ι := (space (2*n+1)).subtypeL
  refine ⟨fun i x => l i x.val,h₀,fun i => ?_,?_⟩
  · exact AnalyticAt.comp (f := ι) (g := l i) (by rw [map_zero]; exact ha i) (ι.analyticAt 0)
  · have ht : Tendsto ι (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (ι.continuous.continuousAt (x:=0)).tendsto
    filter_upwards [ht.eventually he] with x h
    exact h (traceless x) (symm x)

variable {d n : ℕ}

def score (c : Edges) (L : Fin 4 → V d → Mat d) (x : V d) :=
  symScore c (fun i => L i x)

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.analytic_score (h : Section n L) (c : Edges) :
    AnalyticAt ℝ (score c L) 0 := by
  have ht (i j) : AnalyticAt ℝ (fun x => c i j * trace (L i x * L j x)) 0 :=
    analyticAt_const.mul (AnalyticAt.comp
      (g := (traceLinearMap (Fin (2*n+1)) ℝ ℝ).toContinuousLinearMap)
      (f := L i * L j) (ContinuousLinearMap.analyticAt _ _) ((h.ha i).mul (h.ha j)))
  exact (((((ht 0 1).add (ht 0 2)).add (ht 0 3)).add (ht 1 2)).add (ht 1 3)).add (ht 2 3)

private theorem along (x : V d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => r • x) x t := by
  simpa only [one_smul] using! (hasDerivAt_id' t).smul_const x

private theorem along_zero (x : V d) :
    Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 0) := by
  simpa using (along x 0).continuousAt.tendsto

private theorem along_grad (f : V d → ℝ) (x : V d) (t : ℝ)
    (h : AnalyticAt ℝ f (t • x)) :
    deriv (fun r : ℝ => f (r • x)) t = dual d (grad f (t • x)) x := by
  rw [grad,ContinuousLinearEquiv.apply_symm_apply]
  exact (h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt t (along x t)).deriv

private theorem along_hess (f : V d → ℝ) (x : V d) (h : AnalyticAt ℝ f 0) :
    deriv (deriv (fun r : ℝ => f (r • x))) 0 = dual d (hess f 0 x) x := by
  have hg : AnalyticAt ℝ (grad f) 0 :=
    AnalyticAt.comp (g := (dual d).symm.toContinuousLinearMap) (f := fderiv ℝ f)
      (ContinuousLinearMap.analyticAt _ _) h.fderiv
  have hg' : HasDerivAt (fun r : ℝ => grad f (r • x)) (hess f 0 x) 0 :=
    hg.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along x 0) (by simp)
  let G := (ContinuousLinearMap.apply ℝ ℝ x).comp (dual d).toContinuousLinearMap
  apply HasDerivAt.deriv
  apply (G.hasFDerivAt.comp_hasDerivAt 0 hg').congr_of_eventuallyEq
  filter_upwards [(along_zero x).eventually h.eventually_analyticAt] with t ht
  exact along_grad f x t ht

theorem Section.grad_score (h : Section n L) (c : Edges) :
    (grad (score c L) 0).val = KZero n c := by
  let k : V (2*n+1) := ⟨KZero n c,KZero_spec n c⟩
  have he : grad (score c L) 0 = k := by
    apply (dual _).injective
    apply ContinuousLinearMap.ext
    intro x
    have hl (i) : AnalyticAt ℝ (fun r : ℝ => L i (r • x)) 0 := by
      apply AnalyticAt.comp (f := fun r : ℝ => r • x) (g := L i)
      · simpa using h.ha i
      · exact analyticAt_id.smul analyticAt_const
    have h₀ : (fun i => L i ((0:ℝ) • x)) = sPhys n := by funext i; simp [h.h0]
    have he' := (along_zero x).eventually h.he
    have hs : HasDerivAt (fun r : ℝ => ∑ i, L i (r • x)) x.val 0 := by
      apply (((space (2*n+1)).subtypeL.hasFDerivAt.comp_hasDerivAt 0 (along x 0)).const_add
        (bPhys n • (1:Mat (2*n+1)))).congr_of_eventuallyEq
      exact he'.mono fun _ hh => hh.2
    have hd := Contrast.symScore_first c x.val (fun r i => L i (r • x)) h₀
      (fun i => (hl i).differentiableAt) (he'.mono fun _ hh i => (hh.1 i).2) hs
    have hg := along_grad (score c L) x 0 (by simpa using h.analytic_score c)
    rw [zero_smul] at hg
    rw [← hg,dual_apply]
    exact hd.deriv.trans (KZero_pair c x.val (traceless x)).symm
  exact congrArg Subtype.val he

theorem Section.hess_score (h : Section n L) (c : Edges) (x : V (2*n+1))
    (hk : KPhys n c * x.val = x.val * KPhys n c) :
    dual _ (hess (score c L) 0 x) x =
      mPhys n c x.val + meanCross c * trace (x.val * x.val) := by
  have hl (i) : AnalyticAt ℝ (fun r : ℝ => L i (r • x)) 0 := by
    apply AnalyticAt.comp (f := fun r : ℝ => r • x) (g := L i)
    · simpa using h.ha i
    · exact analyticAt_id.smul analyticAt_const
  have h₀ : (fun i => L i ((0:ℝ) • x)) = sPhys n := by funext i; simp [h.h0]
  have he := (along_zero x).eventually h.he
  rw [← along_hess _ _ (h.analytic_score c)]
  exact (symScore_derivs c x.val (traceless x) (symm x) hk (fun r i => L i (r • x)) h₀
    (fun i => (hl i).contDiffAt) (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)).2

end SynchronousBinary.Tsirelson.Response.Phys
