import SynchronousBinary.Four.Approximation.FourMaximalGrowth
import SynchronousBinary.Four.Approximation.FourObjectiveDefinitions
import SynchronousBinary.Shared.Traces.TracialMoments
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Connecting the real variational trace and moment bounds to an actual
normalized positive complex-linear C⋆-algebra trace. -/
noncomputable section
open scoped ComplexOrder
namespace SynchronousBinary.FourGraded
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def realTrace (τ : A →ₚ[ℂ] ℂ) : A →L[ℝ] ℝ :=
  Complex.reCLM.comp ((⟨τ.toLinearMap, map_continuous τ⟩ : A →L[ℂ] ℂ).restrictScalars ℝ)

@[simp] theorem realTrace_apply (τ : A →ₚ[ℂ] ℂ) (x : A) : realTrace τ x=(τ x).re := rfl

def positiveRealTrace (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ x y : A, τ (x*y)=τ (y*x)) : PositiveTrace A where
  toAddHom := (realTrace τ).toLinearMap.toAddHom
  normalized := by simp [hτ]
  cyclic x y := by simp [htr x y]
  positive x := (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1

theorem realTrace_faithful (τ : A →ₚ[ℂ] ℂ)
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0) :
    ∀ x : A, realTrace τ (star x*x)=0 → x=0 := by
  intro x hx
  apply hfaith x
  apply Complex.ext
  · exact hx
  · exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).2.symm

theorem cstar_moments_admissible (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    Admissible (fun i j => (τ (P i*P j)).re) := by
  exact trace_projection_moments_admissible (positiveRealTrace τ hτ htr) P
    (fun i => ⟨(hP i).isIdempotentElem,(hP i).isSelfAdjoint⟩)

theorem admissible_edge_bound (m : Moments (Fin 4)) (hm : Admissible m) :
    ∀ e, |edgeMoments m e| ≤ 1 := by
  have hb (i j : Fin 4) : |m i j| ≤ 1 := by
    rw [abs_of_nonneg (hm.2.1 i j)]
    have hi := hm.2.2.2 i i
    have hij := hm.2.2.1 i j
    linarith
  intro e
  fin_cases e <;> apply hb

theorem cstar_edge_bound (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    ∀ e, |edgeMoments (fun i j => (τ (P i*P j)).re) e| ≤ 1 :=
  admissible_edge_bound _ (cstar_moments_admissible τ hτ htr P hP)

theorem cstar_generic_maximum_subexponential_growth [Nontrivial A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ i (u : unitary A),
      (τ ((u : A)*P i*star (u : A)*(∑ j, sixWeights a i j • P j))).re ≤
        (τ (P i*(∑ j, sixWeights a i j • P j))).re) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) :=
  generic_unitary_maximum_subexponential_growth (realTrace τ)
    (fun x y => by simp [htr x y]) (realTrace_faithful τ hfaith) P hP a ha hmax

end SynchronousBinary.FourGraded
