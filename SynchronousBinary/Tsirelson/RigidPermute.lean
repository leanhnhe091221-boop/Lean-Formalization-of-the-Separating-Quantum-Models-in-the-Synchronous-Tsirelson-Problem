import SynchronousBinary.Tsirelson.PermuteLinear
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-! Appendix A.2. Replacing a single label by an unused one gives the
finite difference of a universal linear relation. Two assignments with
opposite signs then force every unmarked coefficient to vanish. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Finset
set_option maxHeartbeats 500000
variable {ι : Type*} {x m : ι → ℝ} {o : ι} {i j k : Fin 8} {U V : Fin 8 → ℝ}

private lemma three_injective (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → Fin 8) := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [hab.symm,hac.symm,hbc.symm]

private lemma three_permute {a b c : Fin 8} (hij : i ≠ j) (hi : i ≠ 7) (hj : j ≠ 7)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 8), σ i = a ∧ σ j = b ∧ σ 7 = c := by
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair _ _
    (three_injective i j 7 hij hi hj) (three_injective a b c hab hac hbc)
  exact ⟨σ,h 0,h 1,h 2⟩

private lemma unused [Fintype ι] (hn : 10 ≤ Fintype.card ι) (o : ι) (g : Fin 8 → ι) :
    ∃ z, z ≠ o ∧ ∀ k, z ≠ g k := by
  by_contra! h
  have ht : Function.Surjective (fun u : Option (Fin 8) => u.elim o g) := by
    intro z
    by_cases he : z = o
    · exact ⟨none,he.symm⟩
    obtain ⟨k,hk⟩ := h z he
    exact ⟨some k,hk.symm⟩
  have ht' := Fintype.card_le_of_surjective _ ht
  simp only [Fintype.card_option,Fintype.card_fin] at ht'
  omega

private lemma linearValue_difference (g g' : Fin 8 → ι)
    (he : ∀ a, a ≠ k → g' a = g a) (U : Fin 8 → ℝ) :
    linearValue U x g - linearValue U x g' = U k * (x (g k) - x (g' k)) := by
  unfold linearValue
  rw [← sum_sub_distrib,sum_eq_single_of_mem k (mem_univ k),mul_sub]
  intro a _ ha
  rw [he a ha,sub_self]

private lemma LinearEq.difference [Fintype ι] (h : LinearEq x m o i j U V)
    (hn : 10 ≤ Fintype.card ι) (hx : Function.Injective x)
    (g : Fin 8 → ι) (hg : Function.Injective g) (ho : ∀ k, g k ≠ o)
    (hi : i ≠ k) (hj : j ≠ k) (hk : 7 ≠ k) :
    U k * (m (g j) + m (g 7)) = V k * (m (g i) + m (g 7)) := by
  classical
  obtain ⟨z,hz,hu⟩ := unused hn o g
  let e := Equiv.swap (g k) z
  let g' := e ∘ g
  have he : ∀ a, a ≠ k → g' a = g a :=
    fun a ha => Equiv.swap_apply_of_ne_of_ne (hg.ne ha) (hu a).symm
  have he' : g' k = z := Equiv.swap_apply_left _ _
  have ho' : ∀ a, g' a ≠ o := by
    intro a
    by_cases ha : a=k
    · rwa [ha,he']
    · rw [he a ha]
      exact ho a
  have h₁ := (h g hg ho).1
  have h₂ := (h g' (e.injective.comp hg) ho').1
  rw [he _ hi,he _ hj,he _ hk] at h₂
  have h₃ : (linearValue U x g - linearValue U x g') * (m (g j) + m (g 7)) =
      (linearValue V x g - linearValue V x g') * (m (g i) + m (g 7)) := by
    rw [sub_mul,sub_mul,h₁,h₂]
  rw [linearValue_difference g g' he,linearValue_difference g g' he,
    mul_right_comm (U k),mul_right_comm (V k),he'] at h₃
  exact mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne (hu k).symm)) h₃

private lemma linearValue_three (x : ι → ℝ) (g : Fin 8 → ι) (U : Fin 8 → ℝ)
    (hij : i ≠ j) (hi : i ≠ 7) (hj : j ≠ 7)
    (hU : ∀ k, i ≠ k → j ≠ k → 7 ≠ k → U k = 0) :
    linearValue U x g = U i * x (g i) + U j * x (g j) + U 7 * x (g 7) := by
  unfold linearValue
  rw [← sum_subset (subset_univ ({i,j,7} : Finset (Fin 8)))]
  · simp [hij,hi,hj,add_assoc]
  intro k _ hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  rw [hU k (Ne.symm hk.1) (Ne.symm hk.2.1) (Ne.symm hk.2.2),zero_mul]

theorem LinearEq.triple [Fintype ι] (h : LinearEq x m o i j U V) (hn : 10 ≤ Fintype.card ι)
    (hx : Function.Injective x) (hij : i ≠ j) (hi : i ≠ 7) (hj : j ≠ 7)
    (f : Fin 8 → ι) (hf : Function.Injective f) (ho : ∀ k, f k ≠ o)
    (hp : 0 < m (f 0) + m (f 7))
    (hm : ∀ k : Fin 8, k ≠ 0 → k ≠ 7 → m (f k) + m (f 7) < 0) :
    ∃ A B C D E F : ℝ, TripleEq (x ∘ f) (m ∘ f) A B C D E F := by
  have hs (k) (h₁ : i ≠ k) (h₂ : j ≠ k) (h₃ : 7 ≠ k) : U k = 0 ∧ V k = 0 := by
    have hd (a : Fin 8) (ha : a ≠ 1) (ha' : a ≠ 7) :
        U k * (m (f 1) + m (f 7)) = V k * (m (f a) + m (f 7)) := by
      obtain ⟨σ,hs,ht,hu⟩ := three_permute hij hi hj ha ha' (by decide)
      simpa only [Function.comp_apply,hs,ht,hu] using
        h.difference hn hx (f ∘ σ) (hf.comp σ.injective) (fun l => ho (σ l)) h₁ h₂ h₃
    have h₀ := hd 0 (by decide) (by decide)
    have hv : V k = 0 := (mul_eq_mul_left_iff.mp
      (h₀.symm.trans (hd 2 (by decide) (by decide)))).resolve_left
        (ne_of_gt ((hm 2 (by decide) (by decide)).trans hp))
    rw [hv,zero_mul] at h₀
    exact ⟨(mul_eq_zero.mp h₀).resolve_right (hm 1 (by decide) (by decide)).ne,hv⟩
  refine ⟨U i,U j,U 7,V i,V j,V 7,?_⟩
  intro a b c hab hac hbc
  obtain ⟨σ,hu,hv,hw⟩ := three_permute hij hi hj hab hac hbc
  have he := h (f ∘ σ) (hf.comp σ.injective) (fun l => ho (σ l))
  rw [linearValue_three x _ U hij hi hj (fun k a b c => (hs k a b c).1),
    linearValue_three x _ V hij hi hj (fun k a b c => (hs k a b c).2)] at he
  simpa only [Function.comp_apply,hu,hv,hw] using he

end SynchronousBinary.Tsirelson.Permute
