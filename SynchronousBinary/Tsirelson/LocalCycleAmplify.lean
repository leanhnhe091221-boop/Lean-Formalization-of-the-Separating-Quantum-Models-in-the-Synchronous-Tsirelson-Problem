import SynchronousBinary.Tsirelson.LocalCycleDefs
import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace

/-! Nested finite matrix amplifications preserve the localized comparison.
The proof flattens the two indices and keeps the normalization of both traces. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.LocalCycle
open Matrix MatrixSpectral
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

section Algebra

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
  {τ : A →ₗ[ℂ] ℂ} {ρ : B →ₗ[ℂ] ℂ}

theorem pullback (F : B →⋆ₐ[ℂ] A) (hf : ∀ z, τ (F z) = ρ z)
    (hc : Weighted.Transfers τ (fun _ : Fin 5 => 1)) :
    Weighted.Transfers ρ (fun _ : Fin 5 => 1) := by
  intro X hX
  obtain ⟨d,hd,Z,hZ,hl,hq⟩ := hc (F ∘ X) (fun i => (hX i).map F)
  refine ⟨d,hd,Z,hZ,?_,hq.trans_eq ?_⟩
  · intro i k
    rw [hl,Function.comp_apply,← map_pow,hf]
  simp only [Weighted.cost,Function.comp_apply,← map_mul,hf]

def flatten (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Matrix I I (Matrix J J A) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) A :=
  { Matrix.compAlgEquiv I J A ℂ with
    map_smul' := fun _ _ => rfl
    map_star' := fun _ => rfl }

theorem tr_flatten (τ : A →ₗ[ℂ] ℂ) (X : Matrix I I (Matrix J J A)) :
    tr τ (I × J) (flatten I J X) = tr (tr τ J) I X := by
  simp only [tr_apply,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  change (∑ i, ∑ j, τ (X i i j j)) / _ = _
  ring

theorem transfers [Nonempty I] (hc : LocalC τ) :
    Weighted.Transfers (tr τ I) (fun _ : Fin 5 => 1) := by
  let e := Fintype.equivFin I
  let F : Matrix I I A ≃⋆ₐ[ℂ] Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) A :=
    { Matrix.reindexAlgEquiv ℂ A e with
      map_smul' := fun _ _ => rfl
      map_star' := fun X => (Matrix.conjTranspose_reindex e e X).symm }
  refine pullback F.toStarAlgHom ?_ (hc _ Fintype.card_pos)
  intro z
  rw [tr_apply,tr_apply,Fintype.card_fin,← e.sum_comp]
  refine congrArg (· / (Fintype.card I:ℂ)) (Finset.sum_congr rfl fun i _ => ?_)
  change τ (z (e.symm (e i)) (e.symm (e i))) = _
  simp

theorem amplify [Nonempty I] (Φ : Matrix I I A ≃⋆ₐ[ℂ] B)
    (hρ : ∀ X, ρ (Φ X) = tr τ I X) (hc : LocalC τ) : LocalC ρ := by
  intro k hk
  let : NeZero k := ⟨hk.ne'⟩
  let F := Amplify.onEntries (k:=k) Φ.symm.toStarAlgHom
  apply pullback ((flatten (Fin k) I).toStarAlgHom.comp F) _ (transfers hc)
  intro X
  change tr τ (Fin k × I) (flatten (Fin k) I (F X)) = _
  rw [tr_flatten,tr_apply,tr_apply]
  refine congrArg (· / (Fintype.card (Fin k):ℂ)) (Finset.sum_congr rfl fun i _ => ?_)
  change tr τ I (Φ.symm (X i i)) = _
  rw [← hρ,Φ.apply_symm_apply]

end Algebra

section

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem amplify_state [Nonempty I] (Φ : Matrix I I A ≃⋆ₐ[ℂ] B)
    (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hc : LocalC τ.toLinearMap) :
    ∃ ρ : B →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ (∀ a b, ρ (a*b)=ρ (b*a)) ∧
      (∀ X, ρ (Φ X) = tr τ.toLinearMap I X) ∧ LocalC ρ.toLinearMap := by
  let U := representedTrace Φ τ
  have hU := representedTrace_properties Φ τ hu ht
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  let ρ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (c • U.toLinearMap) (by
    intro x hx
    exact mul_nonneg (by unfold c; positivity) (U.map_nonneg hx))
  have hr (x : B) : ρ x = c * U x := rfl
  have hm (X) : ρ (Φ X) = tr τ.toLinearMap I X := by
    rw [hr,tr_apply]
    unfold c U
    rw [representedTrace_map,div_eq_mul_inv,mul_comm]
    rfl
  refine ⟨ρ,?_,?_,hm,amplify Φ hm hc⟩
  · rw [hr]
    unfold c U
    rw [hU.1,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  intro x y
  exact congrArg (c * ·) (hU.2 x y)

end

end SynchronousBinary.Tsirelson.LocalCycle
