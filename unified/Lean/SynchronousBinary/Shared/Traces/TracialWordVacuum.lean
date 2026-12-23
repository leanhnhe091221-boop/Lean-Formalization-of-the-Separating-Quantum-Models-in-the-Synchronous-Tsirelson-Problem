import SynchronousBinary.Shared.Traces.TracialWordOperators
import SynchronousBinary.Shared.Traces.TracialWordInput
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The vacuum vector recovers every prescribed word moment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped InnerProductSpace ComplexOrder
variable {ι : Type*} (f : List ι → ℂ) (hf : IsTracialWordState f)

def wordVector (w : List ι) : Hilbert f hf :=
  ((toPreHilbert f hf (Finsupp.single w 1) : PreHilbert f hf) : Hilbert f hf)

def vacuum : Hilbert f hf := wordVector f hf []

@[simp] theorem projectionOperator_wordVector (i : ι) (w : List ι) :
    projectionOperator f hf i (wordVector f hf w) = wordVector f hf (i::w) := by
  simp only [wordVector, projectionOperator_coe]
  congr 1
  exact prefix_single i w 1

theorem wordValue_vacuum (w : List ι) :
    wordValue (projectionOperator f hf) w (vacuum f hf) = wordVector f hf w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change projectionOperator f hf i
      (wordValue (projectionOperator f hf) w (vacuum f hf)) = _
    rw [ih, projectionOperator_wordVector]

theorem inner_wordVector (u v : List ι) :
    ⟪wordVector f hf u, wordVector f hf v⟫_ℂ = f (u.reverse++v) := by
  simp only [wordVector, UniformSpace.Completion.inner_coe]
  change pairing f (Finsupp.single u 1) (Finsupp.single v 1) = _
  simp [pairing_single_single]

theorem vacuum_norm : ‖vacuum f hf‖ = 1 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (vacuum f hf)
  rw [vacuum, inner_wordVector] at h
  simp only [List.reverse_nil, List.nil_append, hf.normalized] at h
  change ‖vacuum f hf‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg (vacuum f hf)]

def vacuumFunctional : (Hilbert f hf →L[ℂ] Hilbert f hf) →L[ℂ] ℂ :=
  (innerSL ℂ (vacuum f hf)).comp (ContinuousLinearMap.apply ℂ (Hilbert f hf) (vacuum f hf))

@[simp] theorem vacuumFunctional_apply (T : Hilbert f hf →L[ℂ] Hilbert f hf) :
    vacuumFunctional f hf T = ⟪vacuum f hf, T (vacuum f hf)⟫_ℂ := rfl

theorem vacuumFunctional_word (w : List ι) :
    vacuumFunctional f hf (wordValue (projectionOperator f hf) w) = f w := by
  rw [vacuumFunctional_apply, wordValue_vacuum, vacuum, inner_wordVector]
  rfl

theorem vacuumFunctional_one : vacuumFunctional f hf 1 = 1 := by
  simpa only [wordValue, List.map_nil, List.prod_nil] using
    (vacuumFunctional_word f hf []).trans hf.normalized

theorem vacuumFunctional_nonneg (T : Hilbert f hf →L[ℂ] Hilbert f hf) (hT : 0 ≤ T) :
    0 ≤ vacuumFunctional f hf T :=
  (ContinuousLinearMap.nonneg_iff_isPositive T).mp hT |>.inner_nonneg_right _

theorem vacuumFunctional_words_cyclic (u v : List ι) :
    vacuumFunctional f hf (wordValue (projectionOperator f hf) u *
      wordValue (projectionOperator f hf) v) =
    vacuumFunctional f hf (wordValue (projectionOperator f hf) v *
      wordValue (projectionOperator f hf) u) := by
  rw [← wordValue_append, ← wordValue_append, vacuumFunctional_word, vacuumFunctional_word]
  exact hf.cyclic u v

end SynchronousBinary.TracialWords
