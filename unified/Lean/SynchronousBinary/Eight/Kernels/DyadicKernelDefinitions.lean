import SynchronousBinary.Eight.Kernels.Weights
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace SynchronousBinary

/-- The two-level limit in `lem:dyadic-kernel`; `(1/2)^d = 2^(-d)`. -/
def dyadicKernelLimit (d : ℕ) : ℝ :=
  Real.sqrt ((1/2:ℝ)^d)/2 *
    (1/(256+(1/2:ℝ)^d) + 1/(1+256*(1/2:ℝ)^d))

end SynchronousBinary
