import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Split a generic parameter tuple into coefficients and indeterminates
for the rational function field in Appendix A.1. -/
namespace SynchronousBinary.Tsirelson.AppendixA

theorem independent_split {ι J I : Type*} {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (f : J → ι) (g : I → ι) (h : Function.Injective (Sum.elim g f)) :
    AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range (x ∘ f))) (x ∘ g) := by
  apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
  refine (AlgebraicIndependent.sumElim_iff.mp ?_).2
  have he : Sum.elim (x ∘ g) (x ∘ f) = x ∘ Sum.elim g f := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hx.comp _ h

theorem independent_last_three (x : Fin 8 → ℝ) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent
      (IntermediateField.adjoin ℚ
        (Set.range (fun i : Fin 5 => x (Fin.castLE (by decide : 5 ≤ 8) i))))
      ![x 5,x 6,x 7] := by
  let f : Fin 5 → Fin 8 := Fin.castLE (by decide)
  let g : Fin 3 → Fin 8 := ![5,6,7]
  have he : ![x 5,x 6,x 7] = x ∘ g := by funext i; fin_cases i <;> rfl
  rw [he]
  exact independent_split hx f g (by
    intro i j
    cases i with
    | inl i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;> decide
      | inr j => fin_cases i <;> fin_cases j <;> decide
    | inr i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;> decide
      | inr j => simp [f])

theorem transcendental_next {n m : ℕ} (x : Fin n → ℝ) (hx : AlgebraicIndependent ℚ x)
    (hm : m < n) :
    Transcendental (IntermediateField.adjoin ℚ
      (Set.range (fun i : Fin m => x (Fin.castLE hm.le i)))) (x ⟨m,hm⟩) := by
  let f : Fin m → Fin n := Fin.castLE hm.le
  let g : Unit → Fin n := fun _ => ⟨m,hm⟩
  have hne (i : Fin m) : f i ≠ ⟨m,hm⟩ := fun h => i.isLt.ne (congrArg Fin.val h)
  have hi : Function.Injective (Sum.elim g f) := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (hne j h.symm).elim
    · exact (hne i h).elim
    · simpa [f] using h
  exact (algebraicIndependent_singleton_iff ()).mp (independent_split hx f g hi)

theorem transcendental_fifth (x : Fin 8 → ℝ) (hx : AlgebraicIndependent ℚ x) :
    Transcendental (IntermediateField.adjoin ℚ
      (Set.range (fun i : Fin 4 => x (Fin.castLE (by decide : 4 ≤ 8) i)))) (x 4) :=
  transcendental_next x hx (by decide : 4 < 8)

end SynchronousBinary.Tsirelson.AppendixA
