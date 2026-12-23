import SynchronousBinary.Shared.Projections.BinaryProjectionPOVM
import SynchronousBinary.Shared.Projections.POVMMomentSeparation

/-! Lemma eight-separation: non-approximable projection moments give a strictly separated POVM. -/
noncomputable section
namespace SynchronousBinary
open MatrixAnalysis
open scoped ComplexOrder

theorem associated_povm_strict_separation
    {I A : Type*} [Fintype I] [Nonempty I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬ MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    let T := binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹
    let W : Moments (I × Bool) := fun u v => (τ (T u*T v)).re
    (∀ u, 0 ≤ T u) ∧ (∑ u, T u)=1 ∧ ¬ MatrixPOVMApproximable W ∧
      ∃ (Q : I × Bool → I × Bool → ℝ) (β Δ : ℝ),
        (∀ u v, Q u v=Q v u) ∧ 0<Δ ∧ momentObjective Q W=β+Δ ∧
        (∀ x : Moments (I × Bool), MatrixPOVMApproximable x → momentObjective Q x ≤ β) ∧
        (∃ x : Moments (I × Bool), MatrixPOVMApproximable x ∧ momentObjective Q x=β) ∧
        sSup (momentObjective Q '' {x : Moments (I × Bool) | MatrixPOVMApproximable x})=β := by
  dsimp only
  have hc : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hn : ¬ MatrixPOVMApproximable (fun u v =>
      (τ (binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ u*
        binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ v)).re) :=
    fun hm => hnot (binaryProjectionEffects_approximable_implies τ hτ P hP hm)
  refine ⟨binaryProjectionEffects_nonneg P hP _ hc,binaryProjectionEffects_sum P,hn,?_⟩
  apply exists_symmetric_povm_separator _ _ hn
  intro u v
  rw [htr]

end SynchronousBinary
