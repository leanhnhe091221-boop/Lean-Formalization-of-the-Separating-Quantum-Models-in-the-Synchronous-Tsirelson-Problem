import SynchronousBinary.Eight.Words.IntervalWordReplacementLimit
import SynchronousBinary.Shared.Projections.SpectralGapBounds
import SynchronousBinary.Eight.Words.IntervalWordCycleCoefficient
import SynchronousBinary.Eight.Compression.QuadraticEncodingGap
import SynchronousBinary.Eight.Words.BinaryWordEncoding

/-! Actual cyclic-word encoding and comparison errors admit a finite scale
and a positive perturbation smaller than the explicit spectral radius. -/
namespace SynchronousBinary.IntervalWord
open Filter Matrix MatrixSpectral ClockTrace
open scoped Topology ComplexOrder BigOperators

theorem exists_cycle_small_error_parameters {m : ℕ} (hm : 0<m)
    (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (hS : ∀ l∈S, 0<l)
    (hp : ∀ j l, l∈S → 0≤p j l) (hsum : ∀ j, ∑ l∈S, p j l=1)
    (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ)
    (hη : Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    ∃ (R : ℕ) (t : ℝ), 0<t ∧ t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)) ∧
      2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+cycleRemainderConstant S p R*t<δ := by
  have he := cycle_comparison_error_tendsto S p hS hp hsum
  have hlim := (hη.const_mul 2).add he
  simp only [mul_zero,add_zero] at hlim
  obtain ⟨R,hR⟩ := (hlim.eventually (gt_mem_nhds (by linarith : (0:ℝ)<δ/2))).exists
  let C := cycleRemainderConstant S p R
  have hK : 0<2*(|C|+1) := by positivity
  obtain ⟨t,ht,hs⟩ := exists_between
    (lt_min (FiniteSpectral.expansionRadius_pos (levels 256 (cycleLevel S p R))) (div_pos hδ hK))
  have hsmall := lt_of_lt_of_le hs (min_le_left _ _)
  have hfrac := lt_of_lt_of_le hs (min_le_right _ _)
  have hmul := (lt_div_iff₀ hK).mp hfrac
  have hCt : C*t<δ/2 := by
    have hle := mul_le_mul_of_nonneg_right (le_abs_self C) ht.le
    nlinarith
  refine ⟨R,t,ht,hsmall,?_⟩
  change 2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R<δ/2 at hR
  change 2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+C*t<δ
  linarith

theorem exists_cycle_separation_word (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) (Δ : ℝ) (hΔ : 0<Δ) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (c₀ α : ℝ) (R : ℕ) (t : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<α ∧
      true∈word m S p R ∧ false∈word m S p R ∧
      BinaryWord.Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
      0<t ∧ t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)) ∧
      2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+cycleRemainderConstant S p R*t<α*Δ := by
  obtain ⟨S,p,z,c₀,α,hne,hS,hp,hsum,_,hα,hword,_,_,_,_,hη⟩ := exists_encoding_word m hm Q hQ
  have hSpos (l : ℕ) (hl : l∈S) : 0<l := by have := hS l hl; omega
  obtain ⟨R,t,ht,hsmall,herror⟩ := exists_cycle_small_error_parameters hm S p hSpos hp hsum
    Q c₀ α hη (α*Δ) (mul_pos hα hΔ)
  exact ⟨S,p,c₀,α,R,t,hne,hS,hp,hsum,hα,(hword R).1,(hword R).2.1,
    (hword R).2.2.1,ht,hsmall,herror⟩

theorem cycle_encoded_gap_obstruction {m : ℕ} (hm : 0<m)
    (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (hS : ∀ l∈S, 2≤l)
    (Q : Fin m → Fin m → ℝ) (c₀ α β Δ : ℝ) (hα : 0≤α) (R : ℕ) (t : ℝ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (g : Matrix (Fin m) (Fin m) L.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (hg : IsStarProjection g)
    (ht₀ : (∑ j, ρ (g₀ j j))=1) (ht : (∑ j, σ (g j j))=1)
    (hsep : β+Δ≤∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g₀ j l)*g₀ j l)).re)^2)
    (hcomp : (∑ j, ∑ l, Q j l*(Real.sqrt (σ (star (g j l)*g j l)).re)^2)≤β)
    (hcompare :
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t) :
    α*Δ≤2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  have h := encoded_quadratic_gap _ _ _ _ c₀ α β Δ _ _ hα hsep hcomp
    (cycle_spectral_error hm S p hS Q c₀ α R N ρ hρ hρtr g₀ hg₀ ht₀)
    (cycle_spectral_error hm S p hS Q c₀ α R L σ hσ hσtr g hg ht) hcompare
  simpa only [add_assoc] using h

end SynchronousBinary.IntervalWord
