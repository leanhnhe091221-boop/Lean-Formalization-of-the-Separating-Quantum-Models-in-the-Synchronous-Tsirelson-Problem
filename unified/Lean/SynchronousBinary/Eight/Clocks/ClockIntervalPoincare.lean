import SynchronousBinary.Eight.Clocks.ClockIntervalDefinitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The discrete interval Poincare estimate, with arbitrary Hilbert-valued (indeed normed-group-valued) coordinates. -/
noncomputable section
namespace SynchronousBinary.ClockInterval
variable {n : ℕ} {J H : Type*} [NormedAddCommGroup H]

lemma predecessor_succ (j : Fin n) : (finRotate (n+1)).symm j.succ=j.castSucc := by
  apply Fin.ext
  rw [coe_finRotate_symm_of_ne_zero (by simp),Fin.val_succ,Fin.coe_castSucc]
  omega

lemma Partition.surjective (P : Partition n J) : Function.Surjective P.label :=
  fun j => ⟨P.first j,P.label_first j⟩

lemma Partition.predecessor_label (P : Partition n J) (i : Fin (n+1))
    (hi : i≠P.first (P.label i)) : P.label ((finRotate (n+1)).symm i)=P.label i := by
  have hlt : P.first (P.label i) < i := lt_of_le_of_ne (P.first_le i) (Ne.symm hi)
  have hn : i≠0 := by intro he; rw [he] at hlt; exact (Fin.not_lt_zero _) hlt
  apply P.interval_label i
  · apply Fin.le_def.mpr
    rw [coe_finRotate_symm_of_ne_zero hn]
    have hh := Fin.lt_def.mp hlt
    omega
  · exact ((finRotate_symm_lt_iff_ne_zero i).mpr hn).le

lemma norm_sum_sq_le_card (s : Finset (Fin n)) (f : Fin n → H) :
    ‖∑ j ∈ s, f j‖^2 ≤ (s.card:ℝ)*∑ j ∈ s, ‖f j‖^2 := by
  have hn := norm_sum_le s f
  have hc := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => ‖f j‖)
  have hs : 0 ≤ ∑ j ∈ s, ‖f j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

lemma interval_point_bound (P : Partition n J) (v : Fin (n+1) → H) (i : Fin (n+1)) :
    ‖v i-v (P.first (P.label i))‖^2 ≤ (n+1:ℝ)*
      ∑ r with r≠P.first (P.label r), ‖v ((finRotate (n+1)).symm r)-v r‖^2 := by
  classical
  let E : ℝ := ∑ r with r≠P.first (P.label r), ‖v ((finRotate (n+1)).symm r)-v r‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases he : P.first (P.label i)=i
  · simp only [he,sub_self,norm_zero,zero_pow (by decide : 2≠0)]
    positivity
  have hlt : P.first (P.label i) < i := lt_of_le_of_ne (P.first_le i) he
  let a : Fin n := ⟨(P.first (P.label i)).val,by have := i.isLt; have := Fin.lt_def.mp hlt; omega⟩
  let b : Fin n := ⟨i.val-1,by have := i.isLt; have := Fin.lt_def.mp hlt; omega⟩
  have hab : a≤b := by change (P.first (P.label i)).val ≤ i.val-1; have := Fin.lt_def.mp hlt; omega
  have ha : a.castSucc=P.first (P.label i) := rfl
  have hb : b.succ=i := by apply Fin.ext; dsimp [b]; have := Fin.lt_def.mp hlt; omega
  let S := Finset.Icc a b
  let f : Fin n → H := fun j => v j.succ-v j.castSucc
  have htel : (∑ j ∈ S, f j)=v i-v (P.first (P.label i)) := by
    simpa only [S,f,ha,hb] using Fin.sum_Icc_sub hab v
  have hsum : (∑ j ∈ S, ‖f j‖^2) ≤ E := by
    let T := S.map (Fin.succEmb n)
    have hsub : T ⊆ Finset.univ.filter (fun r => r≠P.first (P.label r)) := by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hr
      have hjb : j≤b := (Finset.mem_Icc.mp hj).2
      have haj : a≤j := (Finset.mem_Icc.mp hj).1
      have hl : P.first (P.label i) < j.succ := by
        change (P.first (P.label i)).val<j.val+1
        change (P.first (P.label i)).val≤j.val at haj
        omega
      have hu : j.succ ≤ i := by rw [← hb]; exact Fin.succ_le_succ_iff.mpr hjb
      have hp := P.interval_label i j.succ hl.le hu
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.coe_succEmb]
      rw [hp]
      exact ne_of_gt hl
    have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun r => ‖v ((finRotate (n+1)).symm r)-v r‖^2) (fun _ _ _ => sq_nonneg _)
    change (∑ j ∈ S, ‖f j‖^2) ≤ _
    calc
      _ = ∑ r ∈ T, ‖v ((finRotate (n+1)).symm r)-v r‖^2 := by
        simp only [T,Finset.sum_map,Fin.coe_succEmb,predecessor_succ,f,norm_sub_rev]
      _ ≤ _ := hm
  have hcard : (S.card:ℝ) ≤ n+1 := by
    have hn := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hn
    have hh : S.card≤n+1 := by omega
    exact_mod_cast hh
  rw [← htel]
  calc
    _ ≤ (S.card:ℝ)*∑ j ∈ S, ‖f j‖^2 := norm_sum_sq_le_card S f
    _ ≤ (S.card:ℝ)*E := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hE

lemma interval_poincare (P : Partition n J) (v : Fin (n+1) → H) :
    (∑ i, ‖v i-v (P.first (P.label i))‖^2) ≤ (n+1:ℝ)^2*
      ∑ r with r≠P.first (P.label r), ‖v ((finRotate (n+1)).symm r)-v r‖^2 := by
  classical
  calc
    _ ≤ ∑ i : Fin (n+1), (n+1:ℝ)*
        ∑ r with r≠P.first (P.label r), ‖v ((finRotate (n+1)).symm r)-v r‖^2 :=
      Finset.sum_le_sum fun i _ => interval_point_bound P v i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

end SynchronousBinary.ClockInterval
