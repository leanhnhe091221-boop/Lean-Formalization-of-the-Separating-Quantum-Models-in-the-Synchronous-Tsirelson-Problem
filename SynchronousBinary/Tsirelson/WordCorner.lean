import SynchronousBinary.Tsirelson.ScalarTrace
import Mathlib.Data.Fintype.Option

/-! Elimination of one label from the current two-corner score. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset ScalarTrace

variable {A ι : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [Fintype ι]

def cornerScore (τ : A →ₗ[ℝ] ℝ) (V : ι → A) (H N : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, (f i * τ (X V i) + ∑ j, (H i j * τ (X V i * X V j) +
    N i j * τ (Y V i * Y V j)))

end SynchronousBinary.Tsirelson.Word
