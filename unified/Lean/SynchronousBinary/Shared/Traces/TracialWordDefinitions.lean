import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-! Moment functionals on all finite words. These conditions do not define
quantum realizability: the GNS realization must be proved separately. -/
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

abbrev WordPolynomial (ι : Type*) := List ι →₀ ℂ

def pairing (f : List ι → ℂ) (p q : WordPolynomial ι) : ℂ :=
  p.sum fun u a => q.sum fun v b => star a*b*f (u.reverse++v)

structure IsTracialWordState (f : List ι → ℂ) : Prop where
  normalized : f []=1
  reverse : ∀ w, f w.reverse=star (f w)
  cyclic : ∀ u v, f (u++v)=f (v++u)
  projection : ∀ u v i, f (u++[i,i]++v)=f (u++[i]++v)
  positive : ∀ p : WordPolynomial ι, 0 ≤ (pairing f p p).re
  bounded : ∀ w, ‖f w‖ ≤ 1

end SynchronousBinary.TracialWords
