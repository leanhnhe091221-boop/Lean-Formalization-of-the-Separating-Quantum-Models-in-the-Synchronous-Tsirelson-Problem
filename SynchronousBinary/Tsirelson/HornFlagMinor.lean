import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Pivot coordinates relative to a complete ordered flag. The same square
coordinate minor realizes the tail counts at every level of the flag. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module Finset
open scoped Classical
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {J : Type} [Fintype J]

def tailCount (s : J → Fin d) (k : Fin d) : ℕ := Fintype.card {j // k ≤ s j}

namespace Flag
variable {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
variable (C : H ≃ₗ[ℂ] (Fin d → ℂ)) (V : Submodule ℂ H)

def tail (k : Fin d) : Submodule ℂ H where
  carrier := {x | ∀ j, j < k → C x j = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy j hj := by simp only [map_add,Pi.add_apply,hx j hj,hy j hj,add_zero]
  smul_mem' a x hx j hj := by simp only [map_smul,Pi.smul_apply,hx j hj,smul_zero]

def restrictCoord (s : J → Fin d) : V →ₗ[ℂ] (J → ℂ) where
  toFun v j := C v.val (s j)
  map_add' x y := by ext j; simp
  map_smul' a x := by ext j; simp

omit [FiniteDimensional ℂ H] in
theorem tail_finrank (k : Fin d) :
    finrank ℂ (tail C k) ≤ tailCount id k := by
  let L := restrictCoord C (tail C k) (fun j : {j : Fin d // k ≤ id j} => j.val)
  have hi : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply C.injective
    funext j
    rcases lt_or_ge j k with hj | hj
    · exact (x.property j hj).trans (y.property j hj).symm
    · exact congrFun h ⟨j,hj⟩
  simpa only [tailCount,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

def Pivot (k : Fin d) : Prop :=
  ∃ v : V, C v.val k ≠ 0 ∧ ∀ j, j < k → C v.val j = 0

/-- Picking a vector with each given first nonzero coordinate gives a
triangular linearly independent family. -/
theorem count_pivots (s : J → Fin d) (hs : Function.Injective s)
    (hp : ∀ j, Pivot C V (s j)) : Fintype.card J ≤ finrank ℂ V := by
  choose v hv hv' using hp
  suffices h : LinearIndependent ℂ v from h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  let S := univ.filter (fun i => g i ≠ 0)
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S s hS
  let L : V →ₗ[ℂ] ℂ :=
    (LinearMap.proj (s i)).comp (C.toLinearMap.comp V.subtype)
  have hl := congrArg L hg
  rw [map_sum,map_zero,sum_eq_single i] at hl
  · rw [map_smul,smul_eq_mul] at hl
    exact mul_ne_zero (mem_filter.mp hi).2 (hv i) hl
  · intro k _ hki
    by_cases hk : g k = 0
    · simp [hk]
    have hlt := lt_of_le_of_ne (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)) (hs.ne hki.symm)
    have hz : L (v k) = 0 := hv' k _ hlt
    rw [map_smul,hz,smul_zero]
  · simp

omit [FiniteDimensional ℂ H] in
/-- Every nonzero vector is detected by its first nonzero coordinate. -/
theorem pivot_injective :
    Function.Injective (restrictCoord C V (fun j : {j // Pivot C V j} => j.val)) := by
  intro x y h
  apply Subtype.ext
  apply C.injective
  funext j
  by_contra hj
  let S := univ.filter (fun k => C x.val k ≠ C y.val k)
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S id hS
  have hp : Pivot C V i := by
    refine ⟨x-y,?_,?_⟩
    · simp only [Submodule.coe_sub,map_sub,Pi.sub_apply]
      exact sub_ne_zero.mpr (mem_filter.mp hi).2
    · intro k hk
      simp only [Submodule.coe_sub,map_sub,Pi.sub_apply,sub_eq_zero]
      exact by_contra fun hne => hk.not_ge (hmin k (mem_filter.mpr ⟨mem_univ _,hne⟩))
  exact (mem_filter.mp hi).2 (congrFun h ⟨i,hp⟩)

/-- One coordinate selection works for all tails simultaneously. -/
theorem select :
    ∃ s : Fin (finrank ℂ V) → Fin d, Function.Injective s ∧
      Function.Injective (fun v : V => fun i => C v.val (s i)) ∧
      ∀ k, tailCount s k ≤ finrank ℂ (V ⊓ tail C k : Submodule ℂ H) := by
  have hc : Fintype.card {j // Pivot C V j} = finrank ℂ V := by
    refine le_antisymm (count_pivots C V Subtype.val Subtype.val_injective
      (fun j => j.property)) ?_
    simpa only [finrank_pi] using
      LinearMap.finrank_le_finrank_of_injective (pivot_injective C V)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let s := fun i => (e i).val
  have hi : Function.Injective s := Subtype.val_injective.comp e.injective
  refine ⟨s,hi,?_,?_⟩
  · intro x y h
    apply pivot_injective C V
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun h i
  · intro k
    apply count_pivots C (V ⊓ tail C k) (fun i : {i // k ≤ s i} => s i.val)
      (hi.comp Subtype.val_injective)
    intro i
    obtain ⟨v,hv,hv'⟩ := (e i.val).property
    exact ⟨⟨v.val,v.property,fun j hj => hv' j (hj.trans_le i.property)⟩,hv,hv'⟩

end Flag
end SynchronousBinary.Tsirelson.Weighted.Balance
