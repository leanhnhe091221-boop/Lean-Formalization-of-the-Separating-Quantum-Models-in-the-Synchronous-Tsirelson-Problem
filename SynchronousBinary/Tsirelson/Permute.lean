import Mathlib.Algebra.Algebra.Rat
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-! Appendix A.1 and A.2. The two families of edge transpositions generate
the entire permutation group. An action on a labeled family also carries
every algebraic independence statement on its ordered gaps to every
relabeling, including a change of base root. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι J : Type*} {e : ι → L}

def realized (K : Type*) [Field K] [Algebra K L] (e : ι → L) : Submonoid (Perm ι) where
  carrier := {π | ∃ σ : L ≃ₐ[K] L, ∀ i, σ (e i) = e (π i)}
  one_mem' := ⟨AlgEquiv.refl,fun _ => rfl⟩
  mul_mem' := by
    rintro π π' ⟨σ,hσ⟩ ⟨σ',hσ'⟩
    refine ⟨σ'.trans σ,fun i => ?_⟩
    rw [AlgEquiv.trans_apply,hσ',hσ]
    rfl

def Full (K : Type*) [Field K] [Algebra K L] (e : ι → L) : Prop :=
  ∀ π : Perm ι, ∃ σ : L ≃ₐ[K] L, ∀ i, σ (e i) = e (π i)

theorem full_of_adjacent {n : ℕ} {r : Fin (n+1) → L}
    (h : ∀ i : Fin n, ∃ σ : L ≃ₐ[K] L, ∀ j,
      σ (r j) = r (swap i.castSucc i.succ j)) : Full K r := by
  have hall : (⊤ : Submonoid (Perm (Fin (n+1)))) ≤ realized K r := by
    rw [← Perm.mclosure_swap_castSucc_succ,Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact fun π => hall (Submonoid.mem_top π)

theorem full_of_alternating {n : ℕ} {r : Fin (n+1) → L}
    (hH : ∀ i : Fin n, i.val % 2 = 1 → ∃ σ : L ≃ₐ[K] L, ∀ j,
      σ (r j) = r (swap i.castSucc i.succ j))
    (hG : ∀ i : Fin n, i.val % 2 = 0 → ∃ σ : L ≃ₐ[K] L, ∀ j,
      σ (r j) = r (swap i.castSucc i.succ j)) : Full K r := by
  apply full_of_adjacent
  intro i
  by_cases h : i.val % 2 = 0
  · exact hG i h
  exact hH i (by omega)

theorem Full.relabel [Finite ι] [Finite J] (h : Full K e)
    {f g : J → ι} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (e (f i)) = e (g i) := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  obtain ⟨σ,hσ⟩ := h π
  exact ⟨σ,fun i => by rw [hσ,hπ]⟩

theorem Full.gaps [Finite ι] [Finite J] [CharZero L] (h : Full K e)
    {f g : Option J → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (ha : AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none))) :
    AlgebraicIndependent ℚ (fun j => e (g (some j)) - e (g none)) := by
  obtain ⟨σ,hσ⟩ := h.relabel hf hg
  let φ : L →ₐ[ℚ] L := { σ.toRingEquiv.toRingHom with
    commutes' := by intro q; simp }
  have hm : (fun j => e (g (some j)) - e (g none)) =
      φ ∘ (fun j => e (f (some j)) - e (f none)) := by
    funext j
    change _ = σ _
    rw [map_sub,hσ,hσ]
  rw [hm,φ.algebraicIndependent_iff σ.injective]
  exact ha

theorem Full.difference_injective [CharZero L] (h : Full K e)
    (he : Function.Injective e) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (heq : e i - e j = e k - e l) : i = k ∧ j = l := by
  classical
  suffices hh : i = k by
    subst k
    exact ⟨rfl, he (sub_right_inj.mp heq)⟩
  by_contra hik
  obtain ⟨σ,hσ⟩ := h (swap i k)
  have ht := congrArg σ heq
  simp only [map_sub,hσ,swap_apply_left,swap_apply_right] at ht
  apply hik
  apply he
  by_cases hj : j = k
  · subst j
    by_cases hl : l = i
    · subst l
      linear_combination heq / 2
    rw [swap_apply_right,swap_apply_of_ne_of_ne hl hkl.symm] at ht
    linear_combination (heq - ht) / 3
  rw [swap_apply_of_ne_of_ne hij.symm hj] at ht
  by_cases hl : l = i
  · subst l
    rw [swap_apply_left] at ht
    linear_combination (heq - ht) / 3
  rw [swap_apply_of_ne_of_ne hl hkl.symm] at ht
  linear_combination (heq - ht) / 2

end SynchronousBinary.Tsirelson.Permute
