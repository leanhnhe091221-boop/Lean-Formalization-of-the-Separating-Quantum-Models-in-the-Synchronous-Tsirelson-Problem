import SynchronousBinary.Tsirelson.ArithmeticBlocks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.RingDivision

/-! Analytic branches of a simple monic polynomial over a complex
parameter domain. The parameter is centered at the origin. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Scalar analytic implicit equation over ℂ. -/
theorem complex_implicit_zero (F : E × ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (ha : AnalyticAt ℂ F 0) (hz : F 0 = 0)
    (hd : ∀ v, fderiv ℂ F 0 (0,v) = c * v) :
    ∃ g : E → ℂ, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 (0 : E), F (x,g x) = 0 := by
  let A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 c hc)
  let B := (fderiv ℂ F 0).comp (ContinuousLinearMap.inl ℂ E ℂ)
  let D := (ContinuousLinearEquiv.refl ℂ E).skewProd A B
  let H := fun z : E × ℂ => (z.1,F z)
  have hh : AnalyticAt ℂ H 0 := ((ContinuousLinearMap.fst ℂ E ℂ).analyticAt 0).prod ha
  have h0 : H 0 = 0 := Prod.ext rfl hz
  have hder : HasFDerivAt H D.toContinuousLinearMap 0 := by
    have h' := (ContinuousLinearMap.fst ℂ E ℂ).hasFDerivAt.prodMk
      ha.differentiableAt.hasFDerivAt
    have he : (ContinuousLinearMap.fst ℂ E ℂ).prod (fderiv ℂ F 0) = D.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext
      · rfl
      change fderiv ℂ F 0 z = A z.2 + fderiv ℂ F 0 (z.1,0)
      rw [show A z.2 = c * z.2 from mul_comm _ _,← hd,← map_add]
      simp
    rwa [he] at h'
  have hs : HasStrictFDerivAt H D.toContinuousLinearMap 0 := hder.fderiv ▸ hh.hasStrictFDerivAt
  let h := hs.localInverse H D 0
  have han : AnalyticAt ℂ h (H 0) :=
    (hs.toOpenPartialHomeomorph H).analyticAt_symm'
      hs.mem_toOpenPartialHomeomorph_source hh hder.fderiv
  have hzero : h 0 = 0 := by simpa only [h0] using (show h (H 0) = 0 from hs.localInverse_apply_image)
  have hr : ∀ᶠ y in 𝓝 (0 : E × ℂ), H (h y) = y := h0 ▸ hs.eventually_right_inverse
  rw [h0] at han
  let j := ContinuousLinearMap.inl ℂ E ℂ
  let r := ContinuousLinearMap.snd ℂ E ℂ
  have h₁ : AnalyticAt ℂ h (j 0) := by rw [map_zero]; exact han
  refine ⟨r ∘ h ∘ j,by simp [hzero],(r.analyticAt _).comp (h₁.comp (j.analyticAt _)),?_⟩
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  filter_upwards [hj.eventually hr] with x hx
  have hx₁ : (h (j x)).1 = x := congrArg Prod.fst hx
  have hx₂ : F (h (j x)) = 0 := congrArg Prod.snd hx
  exact (congrArg F (show (x,(h (j x)).2) = h (j x) from Prod.ext hx₁.symm rfl)).trans hx₂

/-- A simple root continues analytically near a regular parameter. -/
theorem complex_root (P : E → ℂ[X]) (r : ℂ)
    (ha : AnalyticAt ℂ (fun z : E × ℂ => (P z.1).eval (r+z.2)) 0)
    (hr : (P 0).eval r = 0) (hs : (P 0).derivative.eval r ≠ 0) :
    ∃ g : E → ℂ, g 0 = r ∧ AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0, (P x).eval (g x) = 0 := by
  let F (z : E × ℂ) := (P z.1).eval (r+z.2)
  have hd (v : ℂ) : fderiv ℂ F 0 (0,v) = (P 0).derivative.eval r * v := by
    have hf : HasFDerivAt F (fderiv ℂ F 0) 0 := ha.differentiableAt.hasFDerivAt
    have hv : HasDerivAt (fun t : ℂ => t * v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).mul_const v
    have hpath : HasDerivAt (fun t : ℂ => ((0:E), t*v)) (0,v) 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : E)).prodMk hv
    have h := hf.comp_hasDerivAt_of_eq 0 hpath (by simp; rfl)
    exact h.unique (((P 0).hasDerivAt r).comp_of_eq 0 (hv.const_add r) (by simp))
  obtain ⟨g,hg,hga,hg'⟩ := complex_implicit_zero F _ hs ha (by simp [F,hr]) hd
  exact ⟨fun x => r+g x,by simp [hg],analyticAt_const.add hga,hg'⟩

variable {ι : Type*} [Fintype ι]

theorem split_of_roots (P : ℂ[X]) (hP : P.Monic) (hd : P.natDegree = Fintype.card ι)
    (r : ι → ℂ) (hi : Function.Injective r) (hr : ∀ i, P.eval (r i) = 0) :
    P = rootBlock Finset.univ r := by
  apply eq_of_monic_of_dvd_of_natDegree_le (rootBlock.monic _ _) hP
  · apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hi.ne hij)))
    exact fun i => dvd_iff_isRoot.mpr (hr i)
  rw [rootBlock.degree,Finset.card_univ,hd]

theorem complex_roots (P : E → ℂ[X]) (r : ι → ℂ)
    (ha : ∀ c, AnalyticAt ℂ (fun z : E × ℂ => (P z.1).eval (c+z.2)) 0)
    (hp : ∀ x, (P x).Monic) (hd : ∀ x, (P x).natDegree = Fintype.card ι)
    (hi : Function.Injective r) (hr : ∀ i, (P 0).eval (r i) = 0)
    (hs : ∀ i, (P 0).derivative.eval (r i) ≠ 0) :
    ∃ g : ι → E → ℂ, (∀ i, AnalyticAt ℂ (g i) 0) ∧
      ∀ᶠ x in 𝓝 0, P x = rootBlock Finset.univ (fun i => g i x) := by
  choose g hg hga he using fun i => complex_root P (r i) (ha _) (hr i) (hs i)
  have hev : ∀ᶠ x in 𝓝 (0 : E), ∀ i j, i ≠ j → g i x ≠ g j x := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have ht := (hga i).continuousAt.tendsto.sub (hga j).continuousAt.tendsto
    rw [hg,hg] at ht
    exact (ht.eventually_ne (sub_ne_zero.mpr (hi.ne hij))).mono
      fun x hx _ => sub_ne_zero.mp hx
  refine ⟨g,hga,?_⟩
  filter_upwards [hev,eventually_all.mpr he] with x hx hx'
  apply split_of_roots _ (hp x) (hd x) _ _ hx'
  intro i j hij
  exact of_not_not fun h => hx i j h hij

end SynchronousBinary.Tsirelson.Word
