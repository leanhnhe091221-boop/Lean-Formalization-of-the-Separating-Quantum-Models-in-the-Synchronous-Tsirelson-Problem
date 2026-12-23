import SynchronousBinary.Shared.Correlations.TensorPowerExpansion
import SynchronousBinary.Shared.Correlations.WordFiltration

/-! Multiplication respects actual word length, including the factors
appearing in the repeated-square expansion. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open FourWordSpan
variable {ι I A : Type*} [Ring A] [Algebra ℂ A]

theorem wordSpace_mul_mem (P : ι → A) {m n : ℕ} {x y : A}
    (hx : x ∈ wordSpace (K := ℂ) P m) (hy : y ∈ wordSpace (K := ℂ) P n) :
    x*y ∈ wordSpace (K := ℂ) P (m+n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨u++v,by simpa using Nat.add_le_add hu hv,by simp [wordValue]⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using (wordSpace (K := ℂ) P (m+n)).add_mem hy hz
    | smul c y _ hy => simpa only [mul_smul_comm] using (wordSpace (K := ℂ) P (m+n)).smul_mem c hy
  | zero => simp
  | add x z _ _ hx hz => simpa only [add_mul] using (wordSpace (K := ℂ) P (m+n)).add_mem hx hz
  | smul c x _ hx => simpa only [smul_mul_assoc] using (wordSpace (K := ℂ) P (m+n)).smul_mem c hx

theorem squareFactors_mem_wordSpace (P : ι → A) (m : ℕ) (a : I → A)
    (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m) (k : ℕ) (j : SquareIndex I k) :
    squareFactors a k j ∈ wordSpace (K := ℂ) P (m*2^k) := by
  induction k with
  | zero => simpa [squareFactors] using ha j
  | succ k ih =>
    simpa only [squareFactors, pow_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.mul_add] using
      wordSpace_mul_mem P (ih j.1) (ih j.2)

end SynchronousBinary.GrowthAnalysis
