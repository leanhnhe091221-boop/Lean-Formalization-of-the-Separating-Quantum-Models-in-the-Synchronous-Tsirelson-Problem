import SynchronousBinary.Shared.Traces.TracialWordFaithful
import SynchronousBinary.Shared.Traces.TracialRealizationDefinitions
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! A word state is realized by projections and a faithful normalized trace
on a genuine C⋆-algebra. The order is the canonical spectral order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped ComplexOrder
variable {ι : Type*} (f : List ι → ℂ) (hf : IsTracialWordState f)

instance generatedAlgebra_isClosed :
    IsClosed (generatedAlgebra f hf : Set (Hilbert f hf →L[ℂ] Hilbert f hf)) :=
  StarSubalgebra.isClosed_topologicalClosure _

abbrev GNSAlgebra := generatedAlgebra f hf

instance (priority := 2000) gnsPartialOrder : PartialOrder (GNSAlgebra f hf) := CStarAlgebra.spectralOrder _
instance gnsStarOrderedRing : StarOrderedRing (GNSAlgebra f hf) :=
  CStarAlgebra.spectralOrderedRing _

def gnsProjection (i : ι) : GNSAlgebra f hf :=
  ⟨projectionOperator f hf i, StarSubalgebra.le_topologicalClosure _
    (by
      change projectionOperator f hf i ∈ allWordSpan (projectionOperator f hf)
      simpa [wordValue] using word_mem_allWordSpan (projectionOperator f hf) [i])⟩

theorem gnsProjection_isStarProjection (i : ι) : IsStarProjection (gnsProjection f hf i) := by
  constructor
  · apply Subtype.ext
    exact projectionOperator_idempotent f hf i
  · apply Subtype.ext
    exact (projectionOperator_selfAdjoint f hf i).star_eq

def gnsTrace : GNSAlgebra f hf →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((vacuumFunctional f hf).toLinearMap.comp (generatedAlgebra f hf).subtype.toLinearMap)
    (by
      let := gnsPartialOrder f hf
      let := gnsStarOrderedRing f hf
      intro a ha
      rw [StarOrderedRing.nonneg_iff] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        exact vacuumFunctional_nonneg f hf _ (star_mul_self_nonneg (b : Hilbert f hf →L[ℂ] Hilbert f hf))
      | zero => simp
      | add x y _ _ hx hy => simpa only [map_add] using add_nonneg hx hy)

@[simp] theorem gnsTrace_apply (a : GNSAlgebra f hf) :
    gnsTrace f hf a = vacuumFunctional f hf a := rfl

theorem gnsTrace_one : gnsTrace f hf 1 = 1 := vacuumFunctional_one f hf

theorem gnsTrace_cyclic (a b : GNSAlgebra f hf) :
    gnsTrace f hf (a*b) = gnsTrace f hf (b*a) :=
  vacuumFunctional_generated_cyclic f hf a.property b.property

theorem gnsTrace_faithful (a : GNSAlgebra f hf) (ha : gnsTrace f hf (star a*a) = 0) :
    a = 0 := by
  apply Subtype.ext
  exact vacuumFunctional_generated_faithful f hf a a.property ha

theorem gnsProjection_word_coe (w : List ι) :
    ((wordValue (gnsProjection f hf) w : GNSAlgebra f hf) : Hilbert f hf →L[ℂ] Hilbert f hf) =
      wordValue (projectionOperator f hf) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change projectionOperator f hf i * ↑(wordValue (gnsProjection f hf) w) =
      projectionOperator f hf i * wordValue (projectionOperator f hf) w
    rw [ih]

theorem gnsTrace_word (w : List ι) : gnsTrace f hf (wordValue (gnsProjection f hf) w) = f w := by
  rw [gnsTrace_apply, gnsProjection_word_coe, vacuumFunctional_word]

def faithfulRealization : FaithfulTracialRealization f where
  Algebra := GNSAlgebra f hf
  trace := gnsTrace f hf
  normalized := gnsTrace_one f hf
  cyclic := gnsTrace_cyclic f hf
  faithful := gnsTrace_faithful f hf
  projections := gnsProjection f hf
  isProjection := gnsProjection_isStarProjection f hf
  moments := gnsTrace_word f hf

theorem exists_faithful_realization (hf : IsTracialWordState f) : Nonempty (FaithfulTracialRealization f) :=
  ⟨faithfulRealization f hf⟩

end SynchronousBinary.TracialWords
