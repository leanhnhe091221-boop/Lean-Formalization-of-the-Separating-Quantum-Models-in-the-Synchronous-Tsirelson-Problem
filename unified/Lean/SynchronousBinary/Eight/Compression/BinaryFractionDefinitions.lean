import SynchronousBinary.Eight.Words.BinaryWordDefinitions
import Mathlib.Data.Real.Basic

/-! Finite prefixes and periodic binary fractions, with the first digit most
significant. The empty word has value zero. -/
noncomputable section
namespace SynchronousBinary.BinaryWord

def prefixValue (w : List Bool) : ℝ := (numeral w:ℝ)/(2:ℝ)^w.length

def periodicFraction (w : List Bool) : ℝ := (numeral w:ℝ)/((2:ℝ)^w.length-1)

end SynchronousBinary.BinaryWord
