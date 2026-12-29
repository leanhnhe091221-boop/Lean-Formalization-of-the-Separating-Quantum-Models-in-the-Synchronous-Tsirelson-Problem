import SynchronousBinary.Tsirelson.ScalarTransfer

/-! ## Reindexing boundary projections on the active pure-power labels -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open Finset
set_option synthInstance.maxHeartbeats 180000
variable {I J : Type} [Fintype I] [Fintype J] {C : Model → Prop}
variable {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)]
namespace Pure
variable (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)
  (e : J ≃ {i : I // p i ≠ 0})


omit [Fintype I] [Fintype J] [Fintype (Lower c H)] [Fintype (TopWord c H)] in
include top only e in
lemma power_equiv (hH : 0 < H) :
    ∃ E : J ≃ TopWord c H, ∀ j, (E j).val = List.replicate (p (e j).val) (e j).val := by
  obtain ⟨φ,inj,range,eq⟩ := power_index p top only hH
  let f := fun t : TopWord c H => (⟨φ t,(eq t).2⟩ : {i : I // p i ≠ 0})
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),fun i => ?_⟩
    have m : i.val ∈ Set.range φ := by
      by_contra ne
      exact i.property (range _ ne)
    obtain ⟨t,ht⟩ := m
    exact ⟨t,Subtype.ext ht⟩
  let L := Equiv.ofBijective f hf
  refine ⟨e.trans L.symm,fun j => ?_⟩
  have h : φ (L.symm (e j)) = (e j).val := congrArg Subtype.val (L.apply_symm_apply (e j))
  exact (eq (L.symm (e j))).1.trans (by rw [h])

def restrictColumn {A : Type*} (V : I → A) (j : J) := V (e j).val

lemma indexed_score {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (σ : A →ₗ[ℝ] ℝ) (V : I → A) (unused : ∀ i, p i = 0 → V i = 0)
    (M R : I → I → ℝ) (f : I → ℝ) (ℓ : J → ℝ) (hf : ∀ i, f (e i).val = ℓ i) :
    cornerScore σ (restrictColumn p e V) (fun i j => M (e i).val (e j).val)
      (fun i j => R (e i).val (e j).val) ℓ = cornerScore σ V M R f := by
  let d := fun i => (e i).val
  have inj : Function.Injective d := fun _ _ h => e.injective (Subtype.ext h)
  have z (i) (h : i ∉ Set.range d) : V i = 0 := by
    apply unused
    by_contra n
    exact h ⟨e.symm ⟨i,n⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  unfold cornerScore
  refine Fintype.sum_of_injective d inj _ _ (fun i h => ?_) (fun i => ?_)
  · simp only [X,Y,z i h,zero_mul,mul_zero,map_zero,sum_const_zero,add_zero]
  · rw [← hf]
    congr 1
    refine Fintype.sum_of_injective d inj _ _ (fun j h => ?_) (fun _ => rfl)
    simp only [X,Y,z j h,zero_mul,mul_zero,map_zero,add_zero]

omit [Fintype I] [Fintype J] in
lemma subcolumn {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (F : Frame c H η A) (E : J ≃ TopWord c H)
    (eq : ∀ j, (E j).val = List.replicate (p (e j).val) (e j).val) (j : J) :
    restrictColumn p e (powerColumn F p) j = F.U (E j) := by
  rw [restrictColumn,powerColumn,if_neg (e j).property,Frame.U,eq]

end Pure

lemma reindex_projection {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (E : I ≃ J) (P : Matrix I I A) (p : IsStarProjection P) (u : A)
    (diag : (∑ i, P i i) = η • u) :
    IsStarProjection (Matrix.reindex E E P) ∧
      (∑ i, Matrix.reindex E E P i i) = η • u := by
  classical
  let Q := Matrix.reindex E E P
  have val (i j) : Q i j = P (E.symm i) (E.symm j) := rfl
  refine ⟨⟨?_,?_⟩,(E.symm.sum_comp (fun i => P i i)).trans diag⟩
  · change Q * Q = Q
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,val]
    exact (E.symm.sum_comp (fun k => P (E.symm i) k * P k (E.symm j))).trans
      (congrArg (fun X : Matrix I I A => X (E.symm i) (E.symm j)) p.isIdempotentElem.eq)
  · change star Q = Q
    apply Matrix.ext
    intro i j
    exact congrArg (fun X : Matrix I I A => X (E.symm i) (E.symm j)) p.isSelfAdjoint.star_eq

end SynchronousBinary.Tsirelson.ScalarTrace
