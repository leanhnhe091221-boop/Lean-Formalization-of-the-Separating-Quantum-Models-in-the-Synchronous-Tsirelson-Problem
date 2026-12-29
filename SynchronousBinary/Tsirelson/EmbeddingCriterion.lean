import SynchronousBinary.Tsirelson.EmbeddingUnitary
import SynchronousBinary.Tsirelson.EmbeddingSeparable
import SynchronousBinary.Tsirelson.Extend
import SynchronousBinary.VonNeumannCStarOrder
import SynchronousBinary.PositiveNormalityDefinitions

/-! §17. The three-by-three test for Connes embeddability.

The countable group used in the proof is dense in the unitary group in
the two-norm. Thus the construction applies both to the separable-predual
case of Lemma 17.1 and to C*-algebras with separable tracial GNS space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open MatrixAnalysis SpectralTest
open scoped ComplexOrder

/-- Every finite tuple of projections in the third amplification has
matrix-approximable pairwise moments. -/
def TripleTest {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → M3 A), (∀ i, IsStarProjection (P i)) →
    MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)

theorem tripleTest_of_all {A : Type*} [Ring A] [StarRing A] {τ : A → ℂ}
    (h : ∀ n, AmplificationTest τ n) : TripleTest τ := by
  intro n P hp
  simpa only [Nat.cast_ofNat] using h n 3 (by decide) P hp

theorem ConnesEmbeddable.triple {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) : TripleTest τ := tripleTest_of_all h.test

section Criterion

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0)

include hτ htr hf

theorem lemma_17_1_unitaries (hsep : UnitarySeparable τ) (ha : TripleTest τ) :
    ConnesEmbeddable τ := by
  obtain ⟨G,hG,⟨z,hz,hz'⟩,hρ⟩ := UnitarySeparable.subgroup τ hsep
  obtain ⟨d,hd,V,ht⟩ := triple_unitary_representation G.subtype z hz hz'
    τ.toLinearMap hτ (map_star τ) ha
  exact connes_of_unitary_representation τ htr hf G.subtype hρ d hd V ht

theorem lemma_17_1_gns (hsep : TopologicalSpace.SeparableSpace τ.GNS) (ha : TripleTest τ) :
    ConnesEmbeddable τ :=
  lemma_17_1_unitaries τ hτ htr hf (UnitarySeparable.of_GNS τ hsep) ha

/-- Lemma 17.1. In the normal, separable-predual case the three-by-three
test yields a trace-preserving embedding in a matrix tracial ultraproduct. -/
theorem lemma_17_1 (hn : NormalTrace τ) (hsep : SeparablePredual A) (ha : TripleTest τ) :
    ConnesEmbeddable τ :=
  lemma_17_1_unitaries τ hτ htr hf (UnitarySeparable.of_predual τ hτ htr hn hsep) ha

theorem connes_iff_triple (hn : NormalTrace τ) (hsep : SeparablePredual A) :
    ConnesEmbeddable τ ↔ TripleTest τ :=
  ⟨ConnesEmbeddable.triple,lemma_17_1 τ hτ htr hf hn hsep⟩

theorem connes_iff_all_tests (hn : NormalTrace τ) (hsep : SeparablePredual A) :
    ConnesEmbeddable τ ↔ ∀ n, AmplificationTest τ n :=
  ⟨ConnesEmbeddable.test,fun h => lemma_17_1 τ hτ htr hf hn hsep (tripleTest_of_all h)⟩

end Criterion

/-- Concrete von Neumann algebra formulation with the inherited operator
order and the project's order-theoretic definition of normality. -/
theorem lemma_17_1_vonNeumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (hn : VonNeumannProjection.NormalOnPositive M τ) (hsep : SeparablePredual M.toStarSubalgebra)
    (ha : TripleTest τ) : ConnesEmbeddable τ :=
  lemma_17_1 τ hτ htr hf hn hsep ha

end SynchronousBinary.Tsirelson

