import SynchronousBinary.Shared.Correlations.WordSpaceMultiplication
import SynchronousBinary.Shared.Traces.TracialWordInput

noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open FourWordSpan
variable {ι A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem wordSpace_star_mem (P : ι → A) (hP : ∀ i, IsSelfAdjoint (P i))
    {m : ℕ} {x : A} (hx : x ∈ wordSpace (K := ℂ) P m) :
    star x ∈ wordSpace (K := ℂ) P m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact Submodule.subset_span ⟨w.reverse,by simpa using hw,
      (TracialWords.wordValue_reverse P hP w).symm⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [star_add] using (wordSpace (K := ℂ) P m).add_mem hx hy
  | smul c x _ hx => simpa only [star_smul] using (wordSpace (K := ℂ) P m).smul_mem (star c) hx

end SynchronousBinary.GrowthAnalysis
