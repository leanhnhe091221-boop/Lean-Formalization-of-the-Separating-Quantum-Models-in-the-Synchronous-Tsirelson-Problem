import SynchronousBinary.Shared.Traces.TracialWordRealization
import SynchronousBinary.Definitions.Tables

/-! Compactness of the full tracial moment set. Word states are only a
parameterization: both directions to actual C⋆-algebra realizations are proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped ComplexOrder
variable {ι : Type*}

def wordMoments (f : List ι → ℂ) : Moments ι := fun i j => (f [i,j]).re

def tracialMomentSet (ι : Type*) : Set (Moments ι) :=
  wordMoments '' {f : List ι → ℂ | IsTracialWordState f}

theorem wordMoments_continuous : Continuous (wordMoments (ι := ι)) := by
  unfold wordMoments
  fun_prop

theorem tracialMomentSet_isCompact : IsCompact (tracialMomentSet ι) :=
  wordState_isCompact.image wordMoments_continuous

theorem cstar_moments_mem {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    (fun i j => (τ (P i*P j)).re) ∈ tracialMomentSet ι := by
  refine ⟨fun w => τ (wordValue P w), trace_isWordState τ hτ htr P hP, ?_⟩
  ext i j
  simp [wordMoments, wordValue]

theorem gnsTrace_moments (f : List ι → ℂ) (hf : IsTracialWordState f) :
    (fun i j => (gnsTrace f hf (gnsProjection f hf i * gnsProjection f hf j)).re) =
      wordMoments f := by
  ext i j
  have h := gnsTrace_word f hf [i,j]
  simpa [wordValue, wordMoments] using congrArg Complex.re h

end SynchronousBinary.TracialWords
