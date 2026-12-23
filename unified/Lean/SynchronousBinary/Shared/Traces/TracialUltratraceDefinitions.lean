import SynchronousBinary.Shared.Traces.TracialSequenceTrace

/-! The actual quotient trace and the constant-sequence star algebra map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialUltrapower
open Filter
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
variable (hτ : τ 1=1) (U : Ultrafilter ι)
include htr hτ

def ultratrace : TraceQuotient τ htr (U : Filter ι) → ℂ :=
  Quotient.lift (sequenceUltratrace τ U) (by
    intro a B h
    exact sequenceUltratrace_eq_of_null_sub τ htr hτ U a B
      ((Submodule.quotientRel_def _).mp h))

def constantSequence : A →⋆ₐ[ℂ] BoundedSequence ι A where
  toFun a := ⟨fun _ => a,⟨‖a‖,norm_nonneg _,fun _ => le_rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def diagonal : A →⋆ₐ[ℂ] TraceQuotient τ htr (U : Filter ι) :=
  (quotientStarAlgHom τ htr (U : Filter ι)).comp constantSequence


end SynchronousBinary.TracialUltrapower
