import SynchronousBinary.Tsirelson.FlowSectionReal
import SynchronousBinary.Tsirelson.WordGenerator

/-! The choice (9.8) is admissible for the gauge construction of §7. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Generator
open Physical
variable {n : ℕ} (w : Rigid.Weights n)

/-- The actual §9.2 generators, complexified and paired with their trace adjoints. -/
def generators : Generators (ofWeights w) :=
  realGenerators w (T w) (T_transpose w) (T_lift w) (T_one w)

theorem generators_apply (i : Fin 4) (X : Rigid.Mat n) :
    (generators w).T i (cplx X) = cplx (T w i X) :=
  extendReal_cplx _ _

end SynchronousBinary.Tsirelson.Word.Generator
