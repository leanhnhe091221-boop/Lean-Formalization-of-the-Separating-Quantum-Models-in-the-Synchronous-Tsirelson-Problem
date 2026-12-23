import SynchronousBinary.Shared.Traces.TracialWordDefinitions
import SynchronousBinary.Definitions.Tables
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Closed moment constraints retaining the synchrony error of a general quantum table. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open TracialWords
variable {ι : Type*}

structure CompatibleWordTable (f : List ι → ℂ) (p : Table ι) : Prop where
  normalized : f []=1
  reverse : ∀ w, f w.reverse=star (f w)
  projection : ∀ u v i, f (u++[i,i]++v)=f (u++[i]++v)
  positive : ∀ q : WordPolynomial ι, 0 ≤ (pairing f q q).re
  bounded : ∀ w, ‖f w‖ ≤ 1
  rotation : ∀ i w, ‖f (i::w)-f (w++[i])‖ ≤ 2*Real.sqrt (p i i true false+p i i false true)
  table_error : ∀ i j a b, |p i j a b-binaryTable (fun i j => (f [i,j]).re) i j a b| ≤
    Real.sqrt (p j j true false+p j j false true)
  table_bounded : ∀ i j a b, |p i j a b| ≤ 1

end SynchronousBinary.QuantumCorrelations
