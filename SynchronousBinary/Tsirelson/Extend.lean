import SynchronousBinary.Tsirelson.ExtendSpan
import SynchronousBinary.Tsirelson.ExtendLimits
import SynchronousBinary.Tsirelson.ExtendTrace
import SynchronousBinary.Tsirelson.Embedding

/-! Lemma 17.1, extension step. A representation matching the complex
character of a two-norm dense subgroup of the unitary group yields an
embedding of the given algebra. No operator norm density is required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis Extend
open scoped ComplexOrder

variable {A Γ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Group Γ]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hf : ∀ a, τ (star a*a)=0 → a=0)
    (ρ : Γ →* unitary A)
    (hρ : ∀ u : unitary A, ∀ ε : ℝ, 0 < ε → ∃ g : Γ,
      (τ (star (u.val - (ρ g).val) * (u.val - (ρ g).val))).re < ε)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)

include htr hf hρ in
/-- Extend the unitary representation itself, preserving the original
trace and keeping the same dimensions and ultrafilter. -/
theorem extend_unitary_representation (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (V : Γ →* unitary (MatrixTracialQuotient d (U : Filter ℕ)))
    (ht : ∀ u, matrixUltratrace d hd U (V u).val = τ (ρ u).val) :
    ∃ F : A →⋆ₐ[ℂ] MatrixTracialQuotient d (U : Filter ℕ),
      Function.Injective F ∧ (∀ a, matrixUltratrace d hd U (F a) = τ a) ∧
      ∀ u, F (ρ u).val = (V u).val := by
  obtain ⟨f, h1, hm, hs, he, hr⟩ :=
    unitary_extension (source_geometry τ htr) (target_geometry d hd U) ρ V ht
      (matrixHilbertEmbedding_injective d hd U) (complete_on_unitaries d hd U hU) hρ
  obtain ⟨F, hi, ht', hF⟩ := extend_span f τ.toLinearMap (matrixUltratraceLinear d hd U)
    h1 hm hs he hf (fun b => (matrixUltratrace_faithful d hd U b).mp)
  exact ⟨F, hi, ht', fun u => (hF (ρ u)).trans (hr u)⟩

include htr hf hρ in
theorem connes_of_unitary_representation
    (V : Γ →* unitary (MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)))
    (ht : ∀ u, matrixUltratrace d hd (hyperfilter ℕ) (V u).val = τ (ρ u).val) :
    ConnesEmbeddable τ := by
  obtain ⟨F, hi, ht', _⟩ := extend_unitary_representation τ htr hf ρ hρ d hd
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop V ht
  exact ⟨d, hd, hyperfilter ℕ, Nat.hyperfilter_le_atTop, F, hi, ht'⟩

end SynchronousBinary.Tsirelson
