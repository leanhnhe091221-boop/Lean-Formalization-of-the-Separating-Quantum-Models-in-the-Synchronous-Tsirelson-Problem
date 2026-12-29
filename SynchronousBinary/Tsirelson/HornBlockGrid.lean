import SynchronousBinary.Tsirelson.HornBlock
import SynchronousBinary.Tsirelson.HornGrid

/-! A grid atom at a/D appears in precisely the first a column cuts.
The average of the cuts therefore recovers the grid operator exactly. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {D : ℕ} {B : Type} [CStarAlgebra B]

theorem Partition.cut_proj (E : Partition B (D+1)) (p : Fin D) :
    IsStarProjection (∑ a, if p.val < a.val then E.P a else 0) := by
  rw [← Finset.sum_filter]
  constructor
  · rw [IsIdempotentElem,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem a ha]
    · exact (E.proj a).isIdempotentElem.eq
    · exact fun b _ hb => E.orth a b (Ne.symm hb)
  · rw [IsSelfAdjoint,star_sum]
    exact Finset.sum_congr rfl (fun a _ => (E.proj a).isSelfAdjoint.star_eq)

theorem grid_card (a : Fin (D+1)) :
    (Finset.univ.filter fun p : Fin D => p.val < a.val).card = a.val := by
  let f : Fin a.val ↪ Fin D := ⟨Fin.castLE (Nat.le_of_lt_succ a.isLt),
    fun i j h => Fin.ext (congrArg (Fin.val : Fin D → ℕ) h)⟩
  have h : (Finset.univ.filter fun p : Fin D => p.val < a.val) = Finset.univ.map f := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    exact ⟨fun hp => ⟨⟨p.val,hp⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem Partition.mean_cut (E : Partition B (D+1)) :
    (1/(D:ℝ)) • (∑ p : Fin D, ∑ a, if p.val < a.val then E.P a else 0) = E.grid := by
  rw [Finset.sum_comm,Finset.smul_sum,Partition.grid,Partition.diag]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,grid_card,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  ring

theorem block_grid {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (D₀ : ℕ), 0 < ε ∧ ∀ {D : ℕ}, 0 < D → D₀ ≤ D →
      ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
      ∀ E : Fin 3 → Partition B (D+1),
        ‖τ.toPreGNS ((∑ j, (E j).grid) - 1)‖ ≤ ε →
        BlockRank τ (fun q : Fin 3 × Fin D =>
          ∑ a : Fin (D+1), if q.2.val < a.val then (E q.1).P a else 0) δ := by
  obtain ⟨ε,D₀,hε,_,hk⟩ := block_rank_uniform hδ
  refine ⟨ε,D₀,hε,?_⟩
  intro D _ hD B _ _ _ τ hτ ht E h
  apply hk hD τ hτ ht _ (fun q => (E q.1).cut_proj q.2)
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  simpa only [Partition.mean_cut] using h

end SynchronousBinary.Tsirelson.Weighted.Horn
