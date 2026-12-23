import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open scoped TensorProduct

abbrev LocalSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev BipartiteSpace (n m : ℕ) := LocalSpace n ⊗[ℂ] LocalSpace m

end SynchronousBinary.GrowthAnalysis
