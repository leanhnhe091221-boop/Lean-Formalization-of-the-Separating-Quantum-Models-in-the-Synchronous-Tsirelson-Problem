import SynchronousBinary.Tsirelson.EmbeddingCriterion
import SynchronousBinary.MatrixUltraproductVonNeumann

/-! Normality of trace-preserving embeddings in matrix tracial limits.

Use the concrete finite von Neumann algebra realization of the limit.
An increasing family in the image has a strong supremum, which equals
the image of the original supremum by faithfulness of the limit trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis VonNeumannProjection
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normality of a positive map by preservation of directed positive suprema. -/
def PreservesPositiveSuprema {B : Type*} [PartialOrder B] (f : A → B) : Prop :=
  ∀ (s : Set A), s.Nonempty → DirectedOn (· ≤ ·) s → (∀ a ∈ s, 0 ≤ a) →
    ∀ S, IsLUB s S → IsLUB (f '' s) (f S)

theorem normal_of_preserving_trace (τ : A →ₚ[ℂ] ℂ) (hn : NormalTrace τ)
    (M : VonNeumannAlgebra H) (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hf : ∀ a, σ (star a*a) = 0 → a = 0)
    (f : A →⋆ₐ[ℂ] M.toStarSubalgebra) (ht : ∀ a, σ (f a) = τ a) :
    PreservesPositiveSuprema f := by
  intro s hs hd hp S hS
  let : Nonempty s := hs.to_subtype
  let : IsDirectedOrder s := hd.isDirectedOrder
  let g (x : s) := f x.val
  have hm : Monotone g := fun _ _ h => OrderHomClass.monotone f h
  have hpos (x : s) : 0 ≤ g x := by
    simpa only [map_zero] using OrderHomClass.monotone f (hp x.val x.property)
  have hb (x : s) : g x ≤ f S := OrderHomClass.monotone f (hS.1 x.property)
  obtain ⟨T,_,hT,_⟩ := bounded_positive_strong_supremum M g hpos hm ‖f S‖ (norm_nonneg _)
    (fun x => CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos x) (hb x))
  have hle : T ≤ f S := hT.2 (by rintro _ ⟨a,rfl⟩; exact hb a)
  have hsle : (τ S).re ≤ (σ T).re := by
    apply (hn s hs hd hp S hS).2
    rintro _ ⟨x,hx,rfl⟩
    change (τ x).re ≤ _
    rw [←ht]
    exact (Complex.le_def.mp (σ.monotone (hT.1 ⟨⟨x,hx⟩,rfl⟩))).1
  have ha := sub_nonneg.mpr hle
  have hz : σ (f S - T) = 0 := by
    have hh := Complex.nonneg_iff.mp (σ.map_nonneg ha)
    apply Complex.ext _ hh.2.symm
    apply le_antisymm _ hh.1
    rw [map_sub,Complex.sub_re,ht]
    exact sub_nonpos.mpr hsle
  have hsqrt : CFC.sqrt (f S - T) = 0 := hf _ (by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ha,hz])
  have he : f S = T := sub_eq_zero.mp (by
    rw [← CFC.sqrt_mul_sqrt_self _ ha,hsqrt,zero_mul])
  have hr : Set.range g = f '' s := by
    ext y
    exact ⟨fun ⟨a,hy⟩ => ⟨a.val,a.property,hy⟩,fun ⟨x,hx,hy⟩ => ⟨⟨x,hx⟩,hy⟩⟩
  rw [←hr,he]
  exact hT

/-- The target matrix ultraproduct can be concretely represented so that
the embedding preserves the trace and all directed positive suprema. -/
theorem ConnesEmbeddable.normal {τ : A →ₚ[ℂ] ℂ} (he : ConnesEmbeddable τ)
    (hn : NormalTrace τ) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert d hd U))
        (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
        (F : MatrixTracialQuotient d (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
        (f : A →⋆ₐ[ℂ] M.toStarSubalgebra), σ 1 = 1 ∧ (∀ a b, σ (a*b) = σ (b*a)) ∧
        (∀ a, σ (star a*a) = 0 → a = 0) ∧ NormalOnPositive M σ ∧
        (∀ x, σ (F x) = matrixUltratrace d hd U x) ∧
        Function.Injective f ∧ (∀ a, σ (f a) = τ a) ∧ PreservesPositiveSuprema f := by
  obtain ⟨d,hd,U,hU,g,hg,ht⟩ := he
  obtain ⟨M,σ,F,hu,htr,hf,hσ,hF⟩ := exists_normal_matrix_ultraproduct d hd U hU
  let f := F.toStarAlgHom.comp g
  have ht' (a : A) : σ (f a) = τ a := (hF _).trans (ht a)
  exact ⟨d,hd,U,hU,M,σ,F,f,hu,htr,hf,hσ,hF,F.injective.comp hg,ht',
    normal_of_preserving_trace τ hn M σ hf f ht'⟩

end SynchronousBinary.Tsirelson

