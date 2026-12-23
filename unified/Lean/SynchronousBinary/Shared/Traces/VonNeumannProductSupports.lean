import SynchronousBinary.Shared.Traces.OperatorSupport

/-! Constructing the range projection used before the same-trace extension in Lemma eight-seven. -/
noncomputable section
namespace SynchronousBinary.OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Both actual supports of a product of projections lie in the von Neumann algebra.
The left support is the least projection containing the range of `D * G`. -/
theorem product_supports (M : VonNeumannAlgebra H) (D G : H →L[ℂ] H)
    (hDm : D∈M) (hGm : G∈M) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R F : H →L[ℂ] H,
      R=leftSupport (D*G) ∧ F=leftSupport (G*D) ∧
      R∈M ∧ F∈M ∧ IsStarProjection R ∧ IsStarProjection F ∧
      R≤D ∧ F≤G ∧ R*G=D*G ∧ F*D=G*D ∧
      R.range=(D*G).range.topologicalClosure ∧ F.range=(G*D).range.topologicalClosure ∧
      (∀ E : H →L[ℂ] H, IsStarProjection E → E*(D*G)=D*G → R≤E) := by
  refine ⟨leftSupport (D*G),leftSupport (G*D),rfl,rfl,
    leftSupport_mem M _ (M.mul_mem hDm hGm),leftSupport_mem M _ (M.mul_mem hGm hDm),
    leftSupport_isProjection _,leftSupport_isProjection _,?_,?_,
    leftSupport_product_right D G hD,leftSupport_product_right G D hG,
    leftSupport_range _,leftSupport_range _,fun E hE he => leftSupport_minimal _ E hE he⟩
  · apply leftSupport_minimal _ D hD
    rw [← mul_assoc,hD.isIdempotentElem.eq]
  · apply leftSupport_minimal _ G hG
    rw [← mul_assoc,hG.isIdempotentElem.eq]

/-- Every projection between the product support and `D` has the exact multiplication
identity required by the trace-square error computation. This is an implication,
not an existence assertion for a prescribed trace. -/
theorem enlarged_support_product (D G E : H →L[ℂ] H)
    (hD : IsStarProjection D) (hE : IsStarProjection E)
    (hlo : leftSupport (D*G)≤E) (hhi : E≤D) : E*G=D*G := by
  have hER := ((leftSupport_isProjection (D*G)).le_iff_mul_eq_right hE).mp hlo
  have hED := (hE.le_iff_mul_eq_left hD).mp hhi
  have hEG : E*(D*G)=D*G := by
    calc
      _ = E*(leftSupport (D*G)*(D*G)) := by rw [leftSupport_mul]
      _ = _ := by rw [← mul_assoc,hER,leftSupport_mul]
  calc
    _ = (E*D)*G := by rw [hED]
    _ = _ := by rw [mul_assoc,hEG]

end SynchronousBinary.OperatorSupport
