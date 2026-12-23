import SynchronousBinary.Four.Growth.GrowthSpatialNorm
import SynchronousBinary.Shared.Traces.TracialGNSRight

/-! The spatial norm bounds the specified trace, not merely some state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology TracialGNS
open scoped InnerProductSpace ComplexOrder
variable {I A : Type*} [Fintype I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The left-right GNS vacuum realizes the specified trace on every finite sum. -/
theorem trace_sum_norm_le_commuting
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (a b : I → A) :
    ‖∑ j, τ (a j*b j)‖ ≤
      ‖∑ j, τ.gnsStarAlgHom (a j)*rightRepresentation τ htr (MulOpposite.op (b j))‖ := by
  let T := ∑ j, τ.gnsStarAlgHom (a j)*rightRepresentation τ htr (MulOpposite.op (b j))
  have he : ⟪vacuum τ, T (vacuum τ)⟫_ℂ = ∑ j, τ (a j*b j) := by
    simp only [T, sum_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact vacuum_inner_left_right τ htr (a j) (MulOpposite.op (b j))
  calc
    ‖∑ j, τ (a j*b j)‖ = ‖⟪vacuum τ, T (vacuum τ)⟫_ℂ‖ := congrArg norm he.symm
    _ ≤ ‖vacuum τ‖ * ‖T (vacuum τ)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖vacuum τ‖ * (‖T‖ * ‖vacuum τ‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg (vacuum τ))
    _ = ‖T‖ := by rw [vacuum_norm τ hτ]; ring

/-- Subexponential growth makes the given faithful tracial functional spatially bounded. -/
theorem trace_sum_norm_le_spatial
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1))
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m)
    (b : I → A) :
    ‖∑ j, τ (a j*b j)‖ ≤
      ‖∑ j, completedSpatial (τ.gnsStarAlgHom (a j))
        (rightRepresentation τ htr (MulOpposite.op (b j)))‖ := by
  exact (trace_sum_norm_le_commuting τ hτ htr a b).trans
    (commuting_norm_le_spatial P hP hg τ.gnsStarAlgHom (left_injective τ hfaith)
      (rightRepresentation τ htr) (right_injective τ htr hfaith)
      τ.gnsStarAlgHom (rightRepresentation τ htr) (left_right_commute τ htr)
      m hm a ha (fun j => MulOpposite.op (b j)))

end SynchronousBinary.GrowthAnalysis
