import SynchronousBinary.Tsirelson.GaloisAxis
import Mathlib.GroupTheory.Perm.Basic

/-! Appendix A.1. A family of labeled two-site blocks and scalar
singletons. No disjointness of the indexing maps needs to be assumed.
Injectivity of the roots identifies either endpoint from its signed
displacement from the block center. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
  [IsGalois K L] [FiniteDimensional K L]
  {ι J : Type*} [DecidableEq ι] [Fintype J]

theorem block_flip (a b : J → ι) (p c : J → K) (e : ι → L)
    (he : Function.Injective e) (hab : ∀ i, a i ≠ b i)
    (hsq : ∀ i k, k = a i ∨ k = b i →
      (e k - algebraMap K L (c i))^2 = algebraMap K L (p i))
    (hfix : ∀ k, (∀ i, k ≠ a i ∧ k ≠ b i) → ∃ t : K, e k = algebraMap K L t)
    (hn : ∀ s : Finset J, s.Nonempty → ¬ IsSquare (∏ i ∈ s, p i)) (i : J) :
    ∃ σ : L ≃ₐ[K] L, ∀ k, σ (e k) = e (Equiv.swap (a i) (b i) k) := by
  have eq_after_sub (t : L) {x y : L} (h : x - t = y - t) : x = y := sub_left_inj.mp h
  let r := fun j => e (a j) - algebraMap K L (c j)
  have hleft (j) : r j ^ 2 = algebraMap K L (p j) := hsq j _ (.inl rfl)
  have hright (j) : e (b j) - algebraMap K L (c j) = -r j := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq j _ (.inr rfl)).trans (hleft j).symm)).resolve_left
    exact fun h => hab j (he (sub_left_inj.mp h)).symm
  obtain ⟨σ,hσ,hrest⟩ := flip p r hleft hn i
  refine ⟨σ,fun k => ?_⟩
  by_cases ha : k = a i
  · rw [ha,Equiv.swap_apply_left]
    apply eq_after_sub (algebraMap K L (c i))
    rw [hright]
    conv_lhs => rw [← σ.commutes,← map_sub]
    exact hσ
  by_cases hb : k = b i
  · rw [hb,Equiv.swap_apply_right]
    apply eq_after_sub (algebraMap K L (c i))
    conv_lhs => rw [← σ.commutes,← map_sub,hright,map_neg,hσ,neg_neg]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  by_cases hk : ∀ j, k ≠ a j ∧ k ≠ b j
  · obtain ⟨t,ht⟩ := hfix k hk
    rw [ht,σ.commutes]
  obtain ⟨j,hj⟩ := not_forall.mp hk
  have hji : j ≠ i := fun h => hj (h.symm ▸ And.intro ha hb)
  apply eq_after_sub (algebraMap K L (c j))
  conv_lhs => rw [← σ.commutes,← map_sub]
  by_cases h : k = a j
  · rw [h]
    exact hrest j hji
  have hb' : k = b j := Classical.byContradiction fun h' => hj ⟨h,h'⟩
  rw [hb',hright,map_neg,hrest j hji]

end SynchronousBinary.Tsirelson.Permute
