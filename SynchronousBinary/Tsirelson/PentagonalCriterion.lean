import SynchronousBinary.Tsirelson.PentagonalSpectrum
import SynchronousBinary.Tsirelson.PentagonalAmplification
import SynchronousBinary.Tsirelson.PentagonConsequences
import SynchronousBinary.Tsirelson.AppendixB2Central

/-! From the four central modes to a physical spectral comparison. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

namespace AppendixB

def centralMatrix (v : Fin 4 → ℤ → ℝ) : Moments (Fin 4) :=
  fun i j => centralForm (v i) (v j)

theorem centralMatrix_symm (v : Fin 4 → ℤ → ℝ) (i j : Fin 4) :
    centralMatrix v i j = centralMatrix v j i := by
  unfold centralMatrix centralForm
  rw [add_comm]

theorem upper_central (v : Fin 4 → ℤ → ℝ) :
    upperSix (centralMatrix v) = centralCoeffs v := by
  funext i; fin_cases i <;> rfl

theorem central_enclosure {v : Fin 4 → ℤ → ℝ} (hv : TrialClose v) :
    CentralEnclosure (centralMatrix v) := by
  unfold CentralEnclosure
  rw [upper_central]
  exact central_box hv

def reference : Moments (Fin 4) :=
  centralMatrix (fun a => trialVec (trialAt a))

theorem reference_enclosed : CentralEnclosure reference := by
  unfold CentralEnclosure reference
  rw [upper_central]
  intro i
  exact (finite_central_box i).le.trans (by norm_num [centralRadius])

end AppendixB

open AppendixB

theorem signs_of_enclosure {K : Moments (Fin 4)} (hc : CentralEnclosure K) :
    ∃ u : Inputs, u.c = upperSix K ∧ SpectralResolution (realK u) u.t (spectral u) ∧
      (∀ i, (centerE u i).trace = 0) ∧ (∀ i j, polar u i j = polar u j i) ∧
      ∀ i, Dual.diff (polar u) i (i+2) < -(67/1000) ∧
        |-Dual.diff (polar u) i (i+2) - (printedMid i : ℝ) / scale| < 1 / 10^6 := by
  obtain ⟨u,hu,_,hp,_,hs⟩ := finite_sign_test _ hc
  exact ⟨u,hu,spectral_resolution u hp,centered_trace u hp,polar_symm u,
    fun i => by rw [polar_diff]; exact hs i⟩

/-- Finite trial data, independently of the infinite-band limit. -/
theorem trial_signs : ∃ u : Inputs, u.c = upperSix reference ∧
    SpectralResolution (realK u) u.t (spectral u) ∧
    ∀ i, Dual.diff (polar u) i (i+2) < -(67/1000) := by
  obtain ⟨u,hu,hs,_,_,h⟩ := signs_of_enclosure reference_enclosed
  exact ⟨u,hu,hs,fun i => (h i).1⟩

/-- An unconditional inverse-cycle gap on the actual interpolation
matrix of the finite certificate. -/
theorem polar_obstruction :
    ∃ u : Inputs, u.c = upperSix reference ∧
      SpectralResolution (realK u) u.t (spectral u) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        τ 1 = 1 ∧ (∀ a b, τ (a*b) = τ (b*a)) ∧ (∀ a, τ (star a*a) = 0 → a = 0) ∧
        VonNeumannProjection.NormalOnPositive N τ ∧ Dual.ZeroSumGap N τ (polar u) := by
  obtain ⟨u,hu,hs,h⟩ := trial_signs
  have hneg (i : Fin 5) : Dual.diff (polar u) i (i+2) < 0 :=
    lt_trans (h i) (by norm_num)
  obtain ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,_,hg⟩ :=
    Dual.inverse_cycle_gap (polar u) (polar_symm u) hneg not_C
  exact ⟨u,hu,hs,H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hg⟩

theorem no_ordered_polar (u : Inputs) : ¬ OrderedClusters (polar u) := by
  intro h
  exact not_C (cycle_of_clusters (polar u) (polar_symm u)
    (fun i => lt_trans (polar_negative u i) (by norm_num)) h)

theorem introduction_of_modes {v : Fin 4 → ℤ → ℝ} (hv : TrialClose v)
    (hr : E 5 → ResponseLimits (centralMatrix v))
    (hc : ClusterVariation (centralMatrix v)) :
    Dichotomy ∧ (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) ∧
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) := by
  have h : CycleReduction := ⟨fun e => cycle_of_variation (central_enclosure hv) (hr e) hc,
    all_E_of_C⟩
  exact ⟨dichotomy_of_cycle_reduction h,fun e => cycle_infima_iff.mp (h.1 e),
    corollary_6_2,cycle_reduction_iff.mp h⟩

/-- The existence of a polynomial test does not require the asymptotic
band construction. It suffices to justify the local chart for finite trial data. -/
theorem spectral_test_of_trial_chart (hc : ClusterVariation reference) :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) :=
  spectral_test_of_estimates reference_enclosed hc pentagon_splitting

end SynchronousBinary.Tsirelson
