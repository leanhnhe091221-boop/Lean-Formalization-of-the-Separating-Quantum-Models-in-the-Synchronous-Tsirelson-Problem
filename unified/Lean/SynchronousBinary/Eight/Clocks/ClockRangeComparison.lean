import SynchronousBinary.Shared.Projections.ProjectionRangeComparison
import SynchronousBinary.Shared.Traces.OperatorSupport

/-! Lemma clock-range with an actual represented range projection. The corner
inverse is supplied only in its defining algebraic form; its square root and the
range projection are constructed by the proof. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
open scoped ComplexOrder
open OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem range_projection_of_factorization (R T C : H →L[ℂ] H)
    (hR : IsStarProjection R) (hRT : R*T=T) (hTC : T*C=R) :
    R=leftSupport T ∧ R.range=T.range := by
  have hPR : leftSupport T*R=R := by rw [←hTC,←mul_assoc,leftSupport_mul]
  refine ⟨le_antisymm ((hR.le_iff_mul_eq_right (leftSupport_isProjection T)).mpr hPR)
    (leftSupport_minimal T R hR hRT),?_⟩
  apply le_antisymm
  · rintro u ⟨v,rfl⟩
    refine ⟨C v,?_⟩
    exact congrArg (fun A : H →L[ℂ] H => A v) hTC
  · rintro u ⟨v,rfl⟩
    refine ⟨T v,?_⟩
    exact congrArg (fun A : H →L[ℂ] H => A v) hRT

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The full range trace comparison. It holds in every represented C-star algebra,
so applies in particular to the finite von Neumann corner of the paper. -/
theorem clock_range_comparison (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (B X : A) (hB : IsStarProjection B) (hX : 0≤X) (hX1 : X≤1)
    (hinv : ∃ C : A, B*C=C ∧ C*B=C ∧ (B*(1-X)*B)*C=B ∧ C*(B*(1-X)*B)=B) :
    ∃ a : A, IsStarProjection a ∧
      π a=leftSupport (CFC.sqrt (1-π X)*π B) ∧
      (π a).range=(CFC.sqrt (1-π X)*π B).range ∧
      a*(CFC.sqrt (1-X)*B)=CFC.sqrt (1-X)*B ∧
      (∃ C : A, (CFC.sqrt (1-X)*B)*C=a) ∧ τ a=τ B ∧
      τ (a*X)≤τ (B*X) ∧
      (τ (a*X)=τ (B*X) ↔ Commute B X) ∧ (Commute B X → a=B) := by
  have hBb : B*(B*(1-X)*B)=B*(1-X)*B := by simp only [←mul_assoc,hB.isIdempotentElem.eq]
  have hbB : (B*(1-X)*B)*B=B*(1-X)*B := by simp only [mul_assoc,hB.isIdempotentElem.eq]
  have hu := (corner_isUnit_iff B (B*(1-X)*B) hB hBb hbB).mpr hinv
  obtain ⟨a,ha,haT,⟨C,hTC⟩,ht,hle,he,heq⟩ :=
    range_comparison τ htr hfaith B (1-X) hB (sub_nonneg.mpr hX1) hu
  have hcomm : Commute B (1-X) ↔ Commute B X := by
    constructor
    · intro hc
      simpa only [sub_sub_cancel] using (Commute.one_right B).sub_right hc
    · intro hc
      exact (Commute.one_right B).sub_right hc
  have hr := range_projection_of_factorization (π a) (π (CFC.sqrt (1-X)*B)) (π C)
    (ha.map π) (by rw [←map_mul,haT]) (by rw [←map_mul,hTC])
  have hD : 0≤1-X := sub_nonneg.mpr hX1
  have hπpos (Z : A) (hZ : 0≤Z) : 0≤π Z := by
    have hs := star_mul_self_nonneg (π (CFC.sqrt Z))
    rwa [←map_star,←map_mul,(CFC.sqrt_nonneg Z).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self Z hZ] at hs
  have hsqrt : π (CFC.sqrt (1-X))=CFC.sqrt (π (1-X)) :=
    (CFC.sqrt_unique (by rw [←map_mul,CFC.sqrt_mul_sqrt_self (1-X) hD])
      (hπpos _ (CFC.sqrt_nonneg (1-X)))).symm
  have hmap : π (CFC.sqrt (1-X)*B)=CFC.sqrt (1-π X)*π B := by
    rw [map_mul,hsqrt,map_sub,map_one]
  rw [hmap] at hr
  simp only [sub_sub_cancel] at hle he heq
  exact ⟨a,ha,hr.1,hr.2,haT,⟨C,hTC⟩,ht,hle,he.trans hcomm,fun hc => heq (hcomm.mpr hc)⟩

end SynchronousBinary.ProjectionCorner
