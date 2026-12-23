import SynchronousBinary.Eight.Words.BinaryWordQuadraticEncoding
import SynchronousBinary.Eight.Clocks.ClockPartitionTraceExpansion

/-! Actual cyclic words uniformly encode prescribed coefficients in the
second-order positive-part trace expansion in every matrix amplification. -/
set_option maxHeartbeats 4000000
universe u
namespace SynchronousBinary.IntervalWord
open BinaryWord Filter Matrix
open scoped Topology BigOperators ComplexOrder CStarAlgebra

theorem exists_trace_encoding_word (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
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
      (∀ (R : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ), ρ 1=1 →
        (∀ a b, ρ (a*b)=ρ (b*a)) →
        ∀ g : Matrix (Fin m) (Fin m) N.toStarSubalgebra,
        IsStarProjection g → (∑ j, ρ (g j j))=1 →
        let I := Position S p R
        let Φ := HilbertMatrix.amplificationEquiv (I := I ⊕ I) N
        let T := MatrixSpectral.representedTrace Φ ρ
        let X := ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g
        let G := Φ X
        let H := Φ (MatrixSpectral.scalarEmbedding (ClockTrace.hamiltonian 256 (positionLevel S p R)))
        let E := Φ (MatrixSpectral.scalarEmbedding (ClockTrace.horizontal (I := I)))
        let q := MatrixSpectral.amplifiedQuadratic ρ
          (MatrixSpectral.scalarDiagonal_hermitian (ClockTrace.levels 256 (positionLevel S p R))) X
        let W : Matrix (I ⊕ I) (Fin m) N.toStarSubalgebra :=
          ClockPartition.columns (positionLabel S p R) (positionLevel S p R)
        Wᴴ*W=1 ∧ IsStarProjection G ∧ T G=1 ∧
        |q-(c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g j l)*g j l)).re)^2)|≤
          maxWeightError hm S p Q c₀ α R ∧
        0<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (positionLevel S p R)) ∧
        ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (positionLevel S p R)) →
          |(T (H+t • G)⁺).re-((T H⁺).re+t*(T (E*G)).re+t^2*q)|≤
            ((Fintype.card (I ⊕ I):ℝ)*
              FiniteSpectral.normalFormBound (ClockTrace.levels 256 (positionLevel S p R)))*|t|^3) := by
  classical
  obtain ⟨S,p,z,c₀,α,hne,hS,hp,hsum,_,hα,hword,hsupport,hmaximum,_,_,herror⟩ :=
    exists_encoding_word m hm Q hQ
  have hS2 : ∀ l∈S, 2≤l := fun l hl => le_trans (by norm_num) (hS l hl)
  refine ⟨S,p,c₀,α,hne,hS,hp,hsum,hα,hword,hsupport,hmaximum,herror,?_⟩
  intro R V _ _ _ N ρ hρ htr g hg htrace
  have hx (i : Position S p R) : 0<positionLevel S p R i := by
    have hi := (hsupport.2 R (positionEquiv S p R i)).1
    rw [positionEquiv_index] at hi
    exact hsupport.1.trans_le hi
  have hx1 (i : Position S p R) : positionLevel S p R i≤1 :=
    (positionLevel_bounds S p hS2 R i).2
  obtain ⟨hG,htG,hq,hr,hexp⟩ := ClockTrace.partition_trace_expansion N ρ hρ htr
    (positionLabel S p R) (positionLabel_surjective S p R) (positionLevel S p R)
    hx hx1 256 (by norm_num) g hg
  have herr := position_quadratic_error hm S p hS2 Q c₀ α R ρ htr g hg htrace
  rw [ClockPartition.quadratic_compression_weights _ (positionLabel_surjective S p R) _
    (fun i => (hx i).le) hx1 ρ htr g hg] at herr
  rw [←hq] at herr hexp
  refine ⟨ClockPartition.columns_isometry _ (positionLabel_surjective S p R) _
    (fun i => (hx i).le) hx1,hG,htG.trans htrace,herr,hr,hexp⟩

end SynchronousBinary.IntervalWord
