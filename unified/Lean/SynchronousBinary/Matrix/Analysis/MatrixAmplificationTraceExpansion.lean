import SynchronousBinary.Shared.Traces.VonNeumannAmplification
import SynchronousBinary.Eight.Compression.RepresentedAmplifiedExpansion

/-! The second-order trace expansion in the actual matrix amplification of
an arbitrary concrete von Neumann algebra. The representation, positive cyclic
amplified trace, spectral projections, radius and cubic constant are constructed. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators

lemma spectral_remainder_constant_nonneg {I : Type*} [Fintype I] (ν : I → ℝ) :
    0≤FiniteSpectral.normalFormBound ν := by
  have hS := FiniteSpectral.sylvesterBound_nonneg ν
  have hν : 0≤∑ i, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  unfold FiniteSpectral.normalFormBound
  positivity

theorem matrix_amplification_trace_expansion {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hinv : IsUnit H) :
    let M := HilbertMatrix.amplification (I := I) N
    let Φ := HilbertMatrix.amplificationEquiv (I := I) N
    let T := representedTrace Φ ρ
    let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := N.toStarSubalgebra))
    let ν : Level hH → ℝ := fun r => r.val
    0<FiniteSpectral.expansionRadius ν ∧
      0≤(Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν ∧
      T 1=(Fintype.card I:ℂ) ∧
      (∀ a b, T (a*b)=T (b*a)) ∧
      ∀ U : M.toStarSubalgebra, IsSelfAdjoint U → ‖U‖≤1 →
        ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
          |(T (φ H+t • U)⁺).re-
            ((T (φ H)⁺).re+t*(T (φ (positiveProjection hH)*U)).re+
              t^2*amplifiedQuadratic ρ hH (Φ.symm U))|≤
            ((Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  classical
  let M := HilbertMatrix.amplification (I := I) N
  let Φ := HilbertMatrix.amplificationEquiv (I := I) N
  obtain ⟨hT,hTtr⟩ := representedTrace_properties Φ ρ hρ htr
  refine ⟨FiniteSpectral.expansionRadius_pos _,
    mul_nonneg (Nat.cast_nonneg _) (spectral_remainder_constant_nonneg _),hT,hTtr,?_⟩
  intro U hU hUnorm
  exact (represented_amplified_expansion M Φ ρ hρ htr H hH hinv U hU hUnorm).2

end SynchronousBinary.MatrixSpectral
