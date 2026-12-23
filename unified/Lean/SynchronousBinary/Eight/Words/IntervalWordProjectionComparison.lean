import SynchronousBinary.Eight.Words.IntervalWordReplacementLimit
import SynchronousBinary.Eight.Clocks.MatchedClockProjectionComparison

/-! The eighth-projection comparison for the actual constructed cyclic word,
with an existential coefficient-algebra competitor and the explicit error. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open Matrix HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder CStarAlgebra

theorem cycle_projection_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R))) :
    let P := cyclePartition hm S p R
    let x := cycleLevel S p R
    let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace Φ ρ
    let U := representedTrace Ψ σ
    let M := amplification (I := Cycle S p R ⊕ Cycle S p R) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let H₀ := Φ (scalarEmbedding (hamiltonian 256 x))
    let H₁ := Ψ (scalarEmbedding (hamiltonian 256 x))
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let P₀ := VonNeumannOrder.support (amplification N) (H₀+t • G₀)⁺
    (∀ Z, U (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M U →
    ∀ G P₈ : M.toStarSubalgebra, IsStarProjection G → IsStarProjection P₈ →
    U G=T G₀ → U (R₀*G)=T (Q₀*G₀) → U (R₁*G)=T (Q₁*G₀) →
    (T (P₀*H₀)).re=(U (P₈*H₁)).re → (T (P₀*G₀)).re=(U (P₈*G)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G₀)=
      U (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G₀)=U (Ψ (scalarEmbedding (ClockScalar.Y x))*G) →
    ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ U G'=1 ∧
      (Real.sqrt (U (star (G-G')*(G-G'))).re)^2≤cycleReplacementError S p R ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  obtain ⟨hb,hstart,hinterior⟩ := cycle_geometry hm S p hS R
  have h := ClockInterval.matched_clock_projection_comparison (cyclePartition hm S p R)
    (cycleLevel S p R) (1/(2:ℝ)^(7+S.sup id)) (by positivity) (fun i => (hb i).1) (fun i => (hb i).2)
    (3/(2:ℝ)^(3+3*R)) (1/25) (by norm_num) hstart hinterior N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀ t ht hsmall
  have he : 16*(3/(2:ℝ)^(3+3*R))*(((word m S p R).length-1:ℕ)+1:ℝ)^2/(1/25)=
      cycleReplacementError S p R := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] using cycle_replacement_formula hm S p R
  simpa only [he,cycleComparisonError,cycleRemainderConstant] using h

end SynchronousBinary.IntervalWord
