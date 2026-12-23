import SynchronousBinary.Four.Growth.GrowthTraceVectorClosure

/-! Include both marginals and the unit: cross moments alone do not control synchrony. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem trace_augmented_moments_mem_spatial_vector_closure
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    let Q : Option (Fin N) → A := Option.elim' 1 P
    (fun ij : Option (Fin N) × Option (Fin N) => (τ (Q ij.1 * Q ij.2)).re) ∈
      closure (convexHull ℝ (vectorMomentSet (fun ij : Option (Fin N) × Option (Fin N) =>
        completedSpatial (τ.gnsStarAlgHom (Q ij.1))
          (rightRepresentation τ htr (MulOpposite.op (Q ij.2)))))) := by
  intro Q
  have hp (ij : Option (Fin N) × Option (Fin N)) : Q ij.1 ∈ wordSpace (K := ℂ) P 1 := by
    cases h : ij.1 with
    | none => exact Submodule.subset_span ⟨[], by simp, by simp [Q, wordValue]⟩
    | some i => exact Submodule.subset_span ⟨[i], by simp, by simp [Q, wordValue]⟩
  have hQ (i : Option (Fin N)) : IsSelfAdjoint (Q i) := by
    cases i with
    | none => exact .one A
    | some i => exact hP i
  obtain ⟨φ, hφ, h1, he⟩ := exists_normalized_spatial_trace_extension τ hτ htr hfaith
    P hP hg 1 zero_lt_one (fun ij : Option (Fin N) × Option (Fin N) => Q ij.1) hp
      (fun ij => Q ij.2)
  have hs (ij : Option (Fin N) × Option (Fin N)) : IsSelfAdjoint
      (completedSpatial (τ.gnsStarAlgHom (Q ij.1))
        (rightRepresentation τ htr (MulOpposite.op (Q ij.2)))) := by
    change star _ = _
    rw [← completedSpatial_star, ← map_star, ← map_star]
    simp only [(hQ ij.1).star_eq, ← MulOpposite.op_star, (hQ ij.2).star_eq]
  simpa only [he] using functional_moments_mem_vector_closure φ hφ h1 _
    (fun ij => (hs ij).isSymmetric)

end SynchronousBinary.GrowthAnalysis
