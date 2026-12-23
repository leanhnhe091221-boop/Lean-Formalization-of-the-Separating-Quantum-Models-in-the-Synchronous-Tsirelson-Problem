import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder
import Mathlib.Tactic.NoncommRing

/-! Partial isometries ordered by extension on their initial projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure PartialIsometry (M : VonNeumannAlgebra H) where
  val : M.toStarSubalgebra
  triple : val*(star val*val)=val

namespace PartialIsometry
variable {M : VonNeumannAlgebra H}

def initial (V : PartialIsometry M) : M.toStarSubalgebra := star V.val*V.val
def final (V : PartialIsometry M) : M.toStarSubalgebra := V.val*star V.val

lemma initial_projection (V : PartialIsometry M) : IsStarProjection V.initial := by
  constructor
  · change (star V.val*V.val)*(star V.val*V.val)=star V.val*V.val
    rw [mul_assoc, V.triple]
  · simp only [initial,IsSelfAdjoint,star_mul,star_star]

lemma final_projection (V : PartialIsometry M) : IsStarProjection V.final := by
  constructor
  · change (V.val*star V.val)*(V.val*star V.val)=V.val*star V.val
    calc
      _=(V.val*(star V.val*V.val))*star V.val := by noncomm_ring
      _=_ := by rw [V.triple]
  · simp only [final,IsSelfAdjoint,star_mul,star_star]

instance : PartialOrder (PartialIsometry M) where
  le V W := V.initial≤W.initial ∧ W.val*V.initial=V.val
  le_refl V := ⟨le_rfl,V.triple⟩
  le_trans U V W huv hvw := by
    refine ⟨huv.1.trans hvw.1,?_⟩
    have hi := (U.initial_projection.le_iff_mul_eq_right V.initial_projection).mp huv.1
    calc
      W.val*U.initial=W.val*(V.initial*U.initial) := by rw [hi]
      _=U.val := by rw [←mul_assoc,hvw.2,huv.2]
  le_antisymm V W hvw hwv := by
    have hi := le_antisymm hvw.1 hwv.1
    have he : V.val=W.val := by
      calc
        _=V.val*V.initial := V.triple.symm
        _=V.val*W.initial := by rw [hi]
        _=W.val := hwv.2
    cases V
    cases W
    cases he
    rfl

lemma initial_mono {V W : PartialIsometry M} (h : V≤W) : V.initial≤W.initial := h.1
lemma extension {V W : PartialIsometry M} (h : V≤W) : W.val*V.initial=V.val := h.2

def zero (M : VonNeumannAlgebra H) : PartialIsometry M := ⟨0,by simp⟩

lemma initial_le_one (V : PartialIsometry M) : V.initial≤1 := V.initial_projection.le_one

lemma gram_cross {V W : PartialIsometry M} (h : V≤W) :
    star W.val*V.val=V.initial ∧ star V.val*W.val=V.initial := by
  have he : star W.val*V.val=V.initial := by
    calc
      _=star W.val*(W.val*V.initial) := by rw [extension h]
      _=W.initial*V.initial := by rw [←mul_assoc]; rfl
      _=V.initial := (V.initial_projection.le_iff_mul_eq_right W.initial_projection).mp (initial_mono h)
  refine ⟨he,?_⟩
  simpa only [star_mul,star_star,V.initial_projection.isSelfAdjoint.star_eq] using congrArg star he

lemma difference_gram {V W : PartialIsometry M} (h : V≤W) :
    star (W.val-V.val)*(W.val-V.val)=W.initial-V.initial := by
  obtain ⟨hWV,hVW⟩ := gram_cross h
  simp only [star_sub,sub_mul,mul_sub,hWV,hVW]
  change W.initial-V.initial-(V.initial-V.initial)=_
  abel

lemma difference_projection {V W : PartialIsometry M} (h : V≤W) :
    IsStarProjection (W.initial-V.initial) :=
  V.initial_projection.sub_of_mul_eq_left W.initial_projection
    ((V.initial_projection.le_iff_mul_eq_left W.initial_projection).mp (initial_mono h))

end PartialIsometry
end SynchronousBinary.VonNeumannOrder
