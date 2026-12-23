import SynchronousBinary.Shared.Analysis.OperatorPolarDecomposition
import SynchronousBinary.Shared.Traces.VonNeumannRangeReplacement

/-! Trace comparison of the actual closed-range support, via polar decomposition in the algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
lemma support_trace_bound (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (T G R : M.toStarSubalgebra) (hG : IsStarProjection G) (hTG : T*G=T)
    (hR : (R : H →L[ℂ] H)=leftSupport (T : H →L[ℂ] H)) :
    (τ R).re≤(τ G).re := by
  obtain ⟨V,hVm,hVT,hVi,hVf⟩ := polar_decomposition M (T : H →L[ℂ] H) T.property
  let W : M.toStarSubalgebra := ⟨V,hVm⟩
  have hf : W*star W=R := by
    apply Subtype.ext
    exact hVf.trans hR.symm
  have hg : (G : H →L[ℂ] H)*star (T : H →L[ℂ] H)=star (T : H →L[ℂ] H) := by
    have h : G*star T=star T := by
      simpa only [star_mul,hG.isSelfAdjoint.star_eq] using congrArg star hTG
    exact congrArg (fun Z : M.toStarSubalgebra => (Z : H →L[ℂ] H)) h
  have hle : star W*W≤G := by
    change star V*V≤(G : H →L[ℂ] H)
    rw [hVi]
    exact leftSupport_minimal _ _ (hG.map M.toStarSubalgebra.subtype) hg
  have ht : τ R=τ (star W*W) := by rw [← hf,htr]
  rw [ht]
  exact (Complex.le_def.mp (τ.monotone hle)).1

set_option maxHeartbeats 1000000 in
theorem range_replacement_with_trace_bound (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R : M.toStarSubalgebra,
      (R : H →L[ℂ] H)=leftSupport ((D : H →L[ℂ] H)*(G : H →L[ℂ] H)) ∧
      IsStarProjection R ∧ R≤D ∧ R*G=D*G ∧ (τ R).re≤(τ G).re ∧
      (R : H →L[ℂ] H).range=((D : H →L[ℂ] H)*(G : H →L[ℂ] H)).range.topologicalClosure ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → E*(D*G)=D*G → R≤E) ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → R≤E → E≤D → τ E=τ G →
        E*G=D*G ∧ (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re) := by
  obtain ⟨R,hr,hp,hd,hg,hra,hm,he⟩ := range_replacement M τ htr D G hD hG
  refine ⟨R,hr,hp,hd,hg,?_,hra,hm,he⟩
  exact support_trace_bound M τ htr (D*G) G R hG
    (by rw [mul_assoc,hG.isIdempotentElem.eq]) hr

end SynchronousBinary.OperatorSupport
