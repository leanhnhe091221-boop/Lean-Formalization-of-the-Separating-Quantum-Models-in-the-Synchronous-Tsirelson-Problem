import SynchronousBinary.Eight.Words.BinaryWordEncoding
import SynchronousBinary.Eight.Words.IntervalWordQuadraticError

/-! Uniform encoding by actual compressed projections. This is the diagonal
spectral quadratic form; identifying it with a positive-part Taylor
coefficient still requires the separate analytic expansion theorem. -/
universe u
namespace SynchronousBinary.IntervalWord
open BinaryWord Filter Matrix
open scoped Topology BigOperators ComplexOrder

theorem exists_quadratic_word (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<α ∧
      (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
        Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
        |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
          (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
        (∀ i : Fin (word m S p R).length,
          periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
        (∀ j : Fin m, start S p R j<(word m S p R).length ∧
          1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
        (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
          1/25≤1-normalizedRead S p R i.val)) ∧
      (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
        1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
      Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) ∧
      (∀ (R : ℕ) (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        (τ : A →ₚ[ℂ] ℂ), (∀ a b, τ (a*b)=τ (b*a)) →
        ∀ (g : Matrix (Fin m) (Fin m) A), IsStarProjection g → (∑ j, τ (g j j))=1 →
        let V : Matrix (Position S p R ⊕ Position S p R) (Fin m) A :=
          ClockPartition.columns (positionLabel S p R) (positionLevel S p R)
        let G := ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g
        Vᴴ*V=1 ∧ IsStarProjection G ∧ (∑ i, τ (G i i))=1 ∧
        |ClockPartition.quadratic τ 256 (positionLevel S p R) G-
          (c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2)|≤
          maxWeightError hm S p Q c₀ α R) := by
  obtain ⟨S,p,z,c₀,α,hne,hS,hp,hsum,_,hα,hword,hsupport,hmaximum,_,_,herror⟩ :=
    exists_encoding_word m hm Q hQ
  have hS2 : ∀ l∈S, 2≤l := fun l hl => le_trans (by norm_num) (hS l hl)
  refine ⟨S,p,c₀,α,hne,hS,hp,hsum,hα,hword,hsupport,hmaximum,herror,?_⟩
  intro R A _ _ _ τ htr g hg htrace
  obtain ⟨hV,hG,ht⟩ := position_compression_properties S p hS2 R τ htr g hg htrace
  exact ⟨hV,hG,ht,position_quadratic_error hm S p hS2 Q c₀ α R τ htr g hg htrace⟩

end SynchronousBinary.IntervalWord
