import SynchronousBinary.Shared.Traces.OperatorSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The inherited operator order on a von Neumann algebra is a star order.
No replacement of that order by an unconnected abstract order is used. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance closed (M : VonNeumannAlgebra H) : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

lemma sqrt_mem (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T∈M) : CFC.sqrt T∈M := by
  rw [←M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have hc : Commute T Y := VonNeumannAlgebra.mem_commutant_iff.mp hY T hT
  exact (hc.cfcₙ_nnreal NNReal.sqrt).symm.eq

instance starOrdered (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    change (z : H →L[ℂ] H)+(x : H →L[ℂ] H)≤(z : H →L[ℂ] H)+(y : H →L[ℂ] H)
    simpa only [add_comm] using add_le_add_left
      (show (x : H →L[ℂ] H)≤(y : H →L[ℂ] H) from h) (z : H →L[ℂ] H)
  · intro a
    constructor
    · intro ha
      refine ⟨⟨CFC.sqrt (a : H →L[ℂ] H),sqrt_mem M _ a.property⟩,?_⟩
      apply Subtype.ext
      change (a : H →L[ℂ] H)=star (CFC.sqrt (a : H →L[ℂ] H))*CFC.sqrt (a : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg (a : H →L[ℂ] H)).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self (a : H →L[ℂ] H) ha]
    · rintro ⟨b,rfl⟩
      exact star_mul_self_nonneg (b : H →L[ℂ] H)

def support (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) : M.toStarSubalgebra :=
  ⟨OperatorSupport.leftSupport (a : H →L[ℂ] H),OperatorSupport.leftSupport_mem M _ a.property⟩

lemma support_isProjection (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    IsStarProjection (support M a) := by
  constructor <;> apply Subtype.ext
  · exact (OperatorSupport.leftSupport_isProjection (a : H →L[ℂ] H)).isIdempotentElem.eq
  · exact (OperatorSupport.leftSupport_isProjection (a : H →L[ℂ] H)).isSelfAdjoint.star_eq

lemma support_mul (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) : support M a*a=a :=
  Subtype.ext (OperatorSupport.leftSupport_mul (a : H →L[ℂ] H))

end SynchronousBinary.VonNeumannOrder
