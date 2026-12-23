import SynchronousBinary.Shared.Projections.ProjectionTraceIdentities

/-! Tracial inequalities obtained from pointwise bounds on actual projection ranges. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorTrace
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma projection_pair_trace_nonneg (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P G : S) (hP : IsStarProjection P) (hG : IsStarProjection G) : 0 ≤ (τ (P*G)).re := by
  have he := projection_product_square_trace τ.toLinearMap.toAddMonoidHom htr P G hP hG
  change τ (star (P*G)*(P*G))=τ (P*G) at he
  rw [← he]
  exact trace_square_nonneg S τ (P*G)

lemma projection_pair_trace_bound (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P Q G : S) (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hG : IsStarProjection G)
    (c : ℝ) (h : ∀ u, ‖(P : H →L[ℂ] H) ((G : H →L[ℂ] H) u)‖^2 ≤
      c*‖(Q : H →L[ℂ] H) ((G : H →L[ℂ] H) u)‖^2) :
    (τ (P*G)).re ≤ c*(τ (Q*G)).re := by
  have hb := trace_square_bound S τ (P*G) (Q*G) c h
  have hP' := projection_product_square_trace τ.toLinearMap.toAddMonoidHom htr P G hP hG
  have hQ' := projection_product_square_trace τ.toLinearMap.toAddMonoidHom htr Q G hQ hG
  change τ (star (P*G)*(P*G))=τ (P*G) at hP'
  change τ (star (Q*G)*(Q*G))=τ (Q*G) at hQ'
  rwa [hP',hQ'] at hb

lemma projection_range_trace_bound (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P G : S) (hP : IsStarProjection P) (hG : IsStarProjection G)
    (c : ℝ) (h : ∀ u, ‖(P : H →L[ℂ] H) ((G : H →L[ℂ] H) u)‖^2 ≤
      c*‖(G : H →L[ℂ] H) u‖^2) : (τ (P*G)).re ≤ c*(τ G).re := by
  have hb := projection_pair_trace_bound S τ htr P 1 G hP (IsStarProjection.one _) hG c h
  simpa only [one_mul] using hb

end SynchronousBinary.OperatorTrace
