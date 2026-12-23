import SynchronousBinary.Shared.Projections.ProjectionPairColumnRoots

/-! The square root acts by the scalar square root on an actual eigenprojection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem sqrt_on_eigenprojection (X Q : A) (hX : 0≤X) (hQ : IsStarProjection Q)
    (x : ℝ) (hx : 0≤x) (hXQ : X*Q=x • Q) : CFC.sqrt X*Q=Real.sqrt x • Q := by
  have hQX : Q*X=x • Q := by
    simpa only [star_mul,star_smul,star_trivial,hQ.isSelfAdjoint.star_eq,hX.isSelfAdjoint.star_eq]
      using congrArg star hXQ
  have hc : Commute X Q := hXQ.trans hQX.symm
  have hr : Commute (CFC.sqrt X) Q := hc.cfcₙ_nnreal NNReal.sqrt
  have hsquare : (CFC.sqrt X*Q)*(CFC.sqrt X*Q)=x • Q := by
    calc
      _=CFC.sqrt X*(Q*CFC.sqrt X)*Q := by noncomm_ring
      _=(CFC.sqrt X*CFC.sqrt X)*(Q*Q) := by rw [hr.symm.eq]; noncomm_ring
      _=x • Q := by rw [CFC.sqrt_mul_sqrt_self _ hX,hQ.isIdempotentElem.eq,hXQ]
  have hscalar : (Real.sqrt x • Q)*(Real.sqrt x • Q)=x • Q := by
    rw [smul_mul_smul_comm,hQ.isIdempotentElem.eq,←pow_two,Real.sq_sqrt hx]
  exact (CFC.sqrt_unique hsquare (hr.mul_nonneg (CFC.sqrt_nonneg _) hQ.nonneg)).symm.trans
    (CFC.sqrt_unique hscalar (smul_nonneg (Real.sqrt_nonneg _) hQ.nonneg))

end SynchronousBinary.ProjectionDifference
