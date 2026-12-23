import SynchronousBinary.Eight.Clocks.ClockDiagonalCoefficient
import SynchronousBinary.Shared.Traces.VonNeumannAmplification

/-! The actual quadratic coefficient and cubic trace expansion for V*g*V^*.
This connects the partition weights to the scalar clock Hamiltonian, including
the full matrix-amplification instance without a representation hypothesis. -/
noncomputable section
namespace SynchronousBinary.ClockTrace
open MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators

theorem represented_partition_expansion {V I J A : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : VonNeumannAlgebra V)
    (Φ : Matrix (I ⊕ I) (I ⊕ I) A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (γ : ℝ) (hγ : 0<γ)
    (g : Matrix J J A) (hg : IsStarProjection g) :
    let T := representedTrace Φ ρ
    let G := Φ (ClockPartition.compression p x g)
    let H := Φ (scalarEmbedding (hamiltonian γ x))
    let E := Φ (scalarEmbedding (horizontal (I := I)))
    let Q := ∑ j, ∑ l, ClockPartition.weight p x γ j l*
      (Real.sqrt (ρ (star (g j l)*g j l)).re)^2
    IsStarProjection G ∧ T G=(∑ j, ρ (g j j)) ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels γ x))
        (ClockPartition.compression p x g)=Q ∧
      0<FiniteSpectral.expansionRadius (levels γ x) ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius (levels γ x) →
        |(T (H+t • G)⁺).re-((T H⁺).re+t*(T (E*G)).re+t^2*Q)|≤
          ((Fintype.card (I ⊕ I):ℝ)*FiniteSpectral.normalFormBound (levels γ x))*|t|^3 := by
  classical
  have hx0 (i : I) : 0≤x i := (hx i).le
  have hG := (ClockPartition.compression_isProjection p hp x hx0 hx1 g hg).map Φ
  have hGn := IsStarProjection.norm_le _ hG
  have hq := amplifiedQuadratic_diagonal M Φ ρ hρ htr (levels γ x)
    (levels_ne_zero γ hγ x hx) (Φ (ClockPartition.compression p x g)) hG.isSelfAdjoint hGn
  rw [Φ.symm_apply_apply,diagonalQuadratic_levels ρ γ hγ x hx,
    ClockPartition.quadratic_compression_weights p hp x hx0 hx1 ρ htr g hg γ] at hq
  have he := represented_diagonal_expansion M Φ ρ hρ htr (levels γ x)
    (levels_ne_zero γ hγ x hx) (Φ (ClockPartition.compression p x g)) hG.isSelfAdjoint hGn
  dsimp only at he
  rw [positiveDiagonal_levels γ hγ x hx,Φ.symm_apply_apply,
    diagonalQuadratic_levels ρ γ hγ x hx,
    ClockPartition.quadratic_compression_weights p hp x hx0 hx1 ρ htr g hg γ] at he
  refine ⟨hG,?_,hq,he⟩
  rw [representedTrace_map]
  exact ClockPartition.compression_trace p hp x hx0 hx1 ρ htr g

theorem partition_trace_expansion {V I J : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (γ : ℝ) (hγ : 0<γ)
    (g : Matrix J J N.toStarSubalgebra) (hg : IsStarProjection g) :
    let Φ := HilbertMatrix.amplificationEquiv (I := I ⊕ I) N
    let T := representedTrace Φ ρ
    let G := Φ (ClockPartition.compression p x g)
    let H := Φ (scalarEmbedding (hamiltonian γ x))
    let E := Φ (scalarEmbedding (horizontal (I := I)))
    let Q := ∑ j, ∑ l, ClockPartition.weight p x γ j l*
      (Real.sqrt (ρ (star (g j l)*g j l)).re)^2
    IsStarProjection G ∧ T G=(∑ j, ρ (g j j)) ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels γ x))
        (ClockPartition.compression p x g)=Q ∧
      0<FiniteSpectral.expansionRadius (levels γ x) ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius (levels γ x) →
        |(T (H+t • G)⁺).re-((T H⁺).re+t*(T (E*G)).re+t^2*Q)|≤
          ((Fintype.card (I ⊕ I):ℝ)*FiniteSpectral.normalFormBound (levels γ x))*|t|^3 := by
  exact represented_partition_expansion (HilbertMatrix.amplification N)
    (HilbertMatrix.amplificationEquiv N) ρ hρ htr p hp x hx hx1 γ hγ g hg

end SynchronousBinary.ClockTrace
