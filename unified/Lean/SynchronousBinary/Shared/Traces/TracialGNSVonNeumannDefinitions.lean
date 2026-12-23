import SynchronousBinary.Shared.Traces.TracialGNSRight
import SynchronousBinary.Shared.Traces.VectorTraceDefinitions

/-! The concrete von Neumann algebra given by the commutant of the existing GNS right representation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))

def vonNeumannAlgebra : VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (rightRepresentation τ htr))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

lemma vonNeumann_mem_iff (T : τ.GNS →L[ℂ] τ.GNS) :
    T∈vonNeumannAlgebra τ htr ↔ ∀ a, rightRepresentation τ htr a*T=T*rightRepresentation τ htr a := by
  change T∈StarSubalgebra.centralizer ℂ (Set.range (rightRepresentation τ htr)) ↔ _
  constructor
  · intro h a
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp h _ ⟨a,rfl⟩).1
  · intro h
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro T ⟨a,rfl⟩
    exact ⟨h a,by simpa only [map_star] using h (star a)⟩

lemma gns_left_mem (a : A) : τ.gnsStarAlgHom a∈vonNeumannAlgebra τ htr :=
  (vonNeumann_mem_iff τ htr _).mpr (fun b => (left_right_commute τ htr a b).symm.eq)

lemma gns_right_mem_commutant (a : Aᵐᵒᵖ) :
    rightRepresentation τ htr a∈(vonNeumannAlgebra τ htr).commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  exact ((vonNeumann_mem_iff τ htr T).mp hT a).symm

def intoVonNeumann : A →⋆ₐ[ℂ] (vonNeumannAlgebra τ htr).toStarSubalgebra :=
  τ.gnsStarAlgHom.codRestrict _ (gns_left_mem τ htr)

lemma gns_commutant_vacuum_dense :
    DenseRange (fun T : (vonNeumannAlgebra τ htr).commutant.toStarSubalgebra =>
      (T : τ.GNS →L[ℂ] τ.GNS) (vacuum τ)) := by
  apply UniformSpace.Completion.denseRange_coe.mono
  rintro u ⟨p,rfl⟩
  refine ⟨⟨rightRepresentation τ htr (MulOpposite.op (τ.ofPreGNS p)),gns_right_mem_commutant τ htr _⟩,?_⟩
  simp only [right_vacuum,MulOpposite.unop_op,PositiveLinearMap.toPreGNS_ofPreGNS]

end SynchronousBinary.TracialGNS
