import SynchronousBinary.Tsirelson.PentagonalSign
import SynchronousBinary.Tsirelson.PentagonalCriterion
import SynchronousBinary.Tsirelson.AppendixBModes
import SynchronousBinary.Tsirelson.DualShift

/-! The infinite modes, six coefficients, and five-site test. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open AppendixB
open scoped Matrix
set_option maxHeartbeats 2000000

/-- Lemma 16.1 using the chain representative of the Hessian. -/
theorem lemma_16_1 :
    ∃ (ω : Fin 4 → ℝ) (v : Fin 4 → ℤ → ℝ) (t : Fin 5 → ℝ) (U : AppendixB.Phys),
      StrictMono ω ∧ (∀ j, Band.SimpleMode (ω j) (v j)) ∧
      (∀ j, |ω j - printedMode j| < 1 / 10^6) ∧
      StrictMono t ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * centeredK (centralMatrix v) * U = Matrix.diagonal (fun i => t (order i)) ∧
      ∀ i, Dual.diff (physicalPolar (centralMatrix v) U) i (i+2) < -(67/1000) ∧
        |-Dual.diff (physicalPolar (centralMatrix v) U) i (i+2) -
          (printedMid i : ℝ)/scale| < 1/10^6 := by
  obtain ⟨ω,v,u,hm,hu,ht,hp,_,hs⟩ := appendix_b_certificate
  have hc : u.c = coeffs (centralMatrix v) := hu.trans (upper_central v).symm
  obtain ⟨U,hU,hU',hK,hM⟩ := ordered_physical hc hp
  refine ⟨ω,v,u.t,U,hm.ordered,hm.mode,hm.location,ht,hU,hU',hK,?_⟩
  intro i
  rw [hM,polar_diff]
  exact hs i

theorem lemma_16_1_obstruction :
    ∃ (ω : Fin 4 → ℝ) (v : Fin 4 → ℤ → ℝ) (U : AppendixB.Phys),
      CertifiedModes ω v ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ¬ OrderedClusters (physicalPolar (centralMatrix v) U) := by
  obtain ⟨ω,v,u,hm,hu,_,hp,_⟩ := appendix_b_certificate
  have hc : u.c = coeffs (centralMatrix v) := hu.trans (upper_central v).symm
  obtain ⟨U,hU,hU',_,hM⟩ := ordered_physical hc hp
  exact ⟨ω,v,U,hm,hU,hU',by rw [hM];exact no_ordered_polar u⟩

end SynchronousBinary.Tsirelson
