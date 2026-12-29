import SynchronousBinary.FourGenericWeights
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Appendix A.1. A rational map with rational coefficients that is
submersive at one regular point preserves algebraic independence.
A putative polynomial relation at a generic input clears denominators
and holds throughout a neighborhood of the regular point. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open MvPolynomial Filter Topology
variable {m n : ℕ}

structure RationalAt (a : (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 f a
  quotient : ∃ p q : MvPolynomial (Fin m) ℚ, aeval a q ≠ 0 ∧
    ∀ z : (Fin m → ℝ), aeval z q ≠ 0 → f z = aeval z p / aeval z q

namespace RationalAt
variable {a : (Fin m → ℝ)} {f g : (Fin m → ℝ) → ℝ}

theorem const (c : ℚ) : RationalAt a (fun _ => (c : ℝ)) :=
  ⟨contDiffAt_const,C c,1,by simp,by simp⟩

theorem zero : RationalAt a (fun _ => 0) := by simpa using const (a := a) 0
theorem one : RationalAt a (fun _ => 1) := by simpa using const (a := a) 1
theorem nat (i : ℕ) : RationalAt a (fun _ => (i : ℝ)) := by
  simpa using const (a := a) i

theorem coord (i : Fin m) : RationalAt a (fun z => z i) :=
  ⟨(contDiff_apply ℝ ℝ i).contDiffAt, X i,1,by simp,by simp⟩

theorem add (hf : RationalAt a f) (hg : RationalAt a g) :
    RationalAt a (fun z => f z + g z) := by
  obtain ⟨p,q,hq,he⟩ := hf.quotient
  obtain ⟨r,s,hs,hh⟩ := hg.quotient
  refine ⟨hf.smooth.add hg.smooth,p*s+q*r,q*s,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq hs
  intro z hz
  rw [map_mul, mul_ne_zero_iff] at hz
  rw [he z hz.1,hh z hz.2,map_add,map_mul,map_mul,map_mul,div_add_div _ _ hz.1 hz.2]

theorem mul (hf : RationalAt a f) (hg : RationalAt a g) :
    RationalAt a (fun z => f z * g z) := by
  obtain ⟨p,q,hq,he⟩ := hf.quotient
  obtain ⟨r,s,hs,hh⟩ := hg.quotient
  refine ⟨hf.smooth.mul hg.smooth,p*r,q*s,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq hs
  intro z hz
  rw [map_mul, mul_ne_zero_iff] at hz
  rw [he z hz.1,hh z hz.2,map_mul,map_mul,div_mul_div_comm]

theorem sub (hf : RationalAt a f) (hg : RationalAt a g) :
    RationalAt a (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem inv (hf : RationalAt a f) (h : f a ≠ 0) :
    RationalAt a (fun z => (f z)⁻¹) := by
  obtain ⟨p,q,hq,he⟩ := hf.quotient
  have hp : aeval a p ≠ 0 := by
    intro hz
    exact h (by rw [he a hq,hz,zero_div])
  refine ⟨hf.smooth.inv h,q*q,p*q,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hp hq
  intro z hz
  rw [map_mul,mul_ne_zero_iff] at hz
  rw [he z hz.2,inv_div,map_mul,map_mul,mul_div_mul_right _ _ hz.2]

theorem sum {ι : Type} (s : Finset ι) (u : (Fin m → ℝ) → ι → ℝ)
    (h : ∀ i, RationalAt a (fun z => u z i)) :
    RationalAt a (fun z => ∑ i ∈ s, u z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (a := a)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem polynomial {F : (Fin m → ℝ) → Fin n → ℝ} (h : ∀ i, RationalAt a (fun z => F z i))
    (p : MvPolynomial (Fin n) ℚ) : RationalAt a (fun z => aeval (F z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const (a := a) c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul (h i)

theorem zero_near (hf : RationalAt a f) {x : (Fin m → ℝ)} (hx : AlgebraicIndependent ℚ x)
    (hz : f x = 0) : ∀ᶠ z in 𝓝 a, f z = 0 := by
  obtain ⟨p,q,hq,he⟩ := hf.quotient
  have hqx : aeval x q ≠ 0 := fun h => hq (by rw [algebraicIndependent_iff.mp hx q h,map_zero])
  have hp : p = 0 := by
    apply algebraicIndependent_iff.mp hx
    rw [he x hqx, div_eq_zero_iff] at hz
    exact hz.resolve_right hqx
  filter_upwards [(FourGraded.rational_polynomial_nonzero_open q).mem_nhds hq] with z hz
  rw [he z hz,hp,map_zero,zero_div]

theorem independent_of_open {F : (Fin m → ℝ) → Fin n → ℝ}
    (h : ∀ i, RationalAt a (fun z => F z i)) (ho : Filter.map F (𝓝 a) = 𝓝 (F a))
    {x : (Fin m → ℝ)} (hx : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ (F x) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he : ∀ᶠ y in 𝓝 (F a), aeval y p = 0 := by
    rw [← ho, Filter.eventually_map]
    exact (polynomial h p).zero_near hx hp
  have hd : ∃ᶠ y in 𝓝 (F a), AlgebraicIndependent ℚ y :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense n (F a))
  obtain ⟨y,hy,hy'⟩ := (hd.and_eventually he).exists
  exact algebraicIndependent_iff.mp hy p hy'

theorem independent_of_surjective {F : (Fin m → ℝ) → Fin n → ℝ}
    (h : ∀ i, RationalAt a (fun z => F z i)) (hs : Function.Surjective (fderiv ℝ F a))
    {x : (Fin m → ℝ)} (hx : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ (F x) := by
  have hc : ContDiffAt ℝ 1 F a := contDiffAt_pi.mpr fun i => (h i).smooth
  exact independent_of_open h ((hc.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hs)) hx

/-- Row `l` is the derivative in the `l`-th parameter, so the matrix
shown in the paper is the transpose of the usual derivative matrix. -/
theorem independent_of_minor {F : (Fin m → ℝ) → Fin m → ℝ}
    (h : ∀ i, RationalAt a (fun z => F z i))
    (path : Fin m → ℝ → Fin m → ℝ)
    (hp : ∀ l, path l 0 = a)
    (hd : ∀ l, HasDerivAt (path l) (Pi.single l 1) 0)
    (hdet : (Matrix.of fun l j => deriv (fun t => F (path l t) j) 0).det ≠ 0)
    {x : Fin m → ℝ} (hx : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ (F x) := by
  apply independent_of_surjective h _ hx
  have hc : ContDiffAt ℝ 1 F a := contDiffAt_pi.mpr fun i => (h i).smooth
  let D := (fderiv ℝ F a).toLinearMap
  have hm : (Matrix.of fun l j => deriv (fun t => F (path l t) j) 0) =
      (LinearMap.toMatrix' D).transpose := by
    ext l j
    have hh := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hd l) (hp l).symm
    exact (hasDerivAt_pi.mp hh j).deriv
  rw [hm,Matrix.det_transpose] at hdet
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨z,hz⟩ := hs y
  exact ⟨z,by rw [LinearMap.toMatrix'_mulVec] at hz; exact hz⟩

end RationalAt
end SynchronousBinary.Tsirelson.AppendixA
