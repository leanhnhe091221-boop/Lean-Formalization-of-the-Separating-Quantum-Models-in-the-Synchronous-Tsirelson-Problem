import SynchronousBinary.Shared.Rigidity.HilbertRectMatrix
import SynchronousBinary.Shared.Traces.VonNeumannAmplification

/-! Rectangular matrices over a von Neumann algebra act on its Hilbert sums. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.HilbertMatrix
open Matrix
variable {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def representedRect (N : VonNeumannAlgebra H) (X : Matrix I J N.toStarSubalgebra) :
    Space J H →L[ℂ] Space I H := ofRectMatrix (fun i j => (X i j : H →L[ℂ] H))

lemma representedRect_mul (N : VonNeumannAlgebra H)
    (X : Matrix I J N.toStarSubalgebra) (Y : Matrix J K N.toStarSubalgebra) :
    representedRect N (X*Y)=(representedRect N X).comp (representedRect N Y) := by
  let X' : Matrix I J (H →L[ℂ] H) := fun i j => (X i j : H →L[ℂ] H)
  let Y' : Matrix J K (H →L[ℂ] H) := fun j k => (Y j k : H →L[ℂ] H)
  have he : (fun i k => ((X*Y) i k : H →L[ℂ] H))=X'*Y' := by
    apply Matrix.ext
    intro i k
    change N.toStarSubalgebra.subtype (∑ j, X i j*Y j k)=
      ∑ j, N.toStarSubalgebra.subtype (X i j*Y j k)
    exact map_sum _ _ _
  change ofRectMatrix (fun i k => ((X*Y) i k : H →L[ℂ] H))=_
  rw [he,ofRectMatrix_mul]
  rfl

lemma representedRect_adjoint (N : VonNeumannAlgebra H) (X : Matrix I J N.toStarSubalgebra) :
    representedRect N Xᴴ=(representedRect N X).adjoint := by
  change ofRectMatrix ((fun i j => (X i j : H →L[ℂ] H))ᴴ)=_
  exact ofRectMatrix_adjoint _

lemma representedRect_square (N : VonNeumannAlgebra H) (X : Matrix I I N.toStarSubalgebra) :
    representedRect N X=(amplificationEquiv N X).val := rfl

end SynchronousBinary.HilbertMatrix
