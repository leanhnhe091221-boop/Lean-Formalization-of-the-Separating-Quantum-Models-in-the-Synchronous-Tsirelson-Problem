import SynchronousBinary.Tsirelson.PermuteMatching
import SynchronousBinary.Tsirelson.GapIndependentSplit
import SynchronousBinary.Tsirelson.AppendixACaseI

/-! Coefficients of the rational path and a simple diagonal base point. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Permute
set_option maxHeartbeats 1300000

variable {n : ℕ} {q : Rigid.Weights n} {x : Fin 8 → ℝ}

def firstFour (x : Fin 8 → ℝ) :=
  IntermediateField.adjoin ℚ (Set.range (fun i : Fin 4 => x (Fin.castLE (by decide : 4 ≤ 8) i)))

def firstFive (x : Fin 8 → ℝ) :=
  IntermediateField.adjoin ℚ (Set.range (fun i : Fin 5 => x (Fin.castLE (by decide : 5 ≤ 8) i)))

theorem four_le_five (x : Fin 8 → ℝ) : firstFour x ≤ firstFive x := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castSucc,rfl⟩

theorem mem_four (x : Fin 8 → ℝ) (i : Fin 8) (h : i.val < 4) : x i ∈ firstFour x :=
  IntermediateField.subset_adjoin ℚ _ ⟨⟨i.val,h⟩,rfl⟩

theorem fifth_not_mem (hx : AlgebraicIndependent ℚ x) : x 4 ∉ firstFour x := by
  intro h
  exact (transcendental_fifth x hx)
    (isAlgebraic_algebraMap (A := ℝ) (⟨x 4,h⟩ : firstFour x))

theorem Matches.b_mem (h : Matches q (pad8 x)) : q.b ∈ firstFour x := by
  rw [← h.balance,realB]
  let F := firstFour x
  exact F.mul_mem (F.sub_mem (F.add_mem (F.add_mem F.one_mem (mem_four x 0 (by decide)))
    (mem_four x 1 (by decide))) (mem_four x 2 (by decide))) (F.inv_mem (natCast_mem F (2*n+1)))

theorem Matches.x_mem (h : Matches q (pad8 x)) (i : Rigid.Site n) :
    q.first.x i ∈ firstFour x := by
  rw [← h.x,realX,h.balance]
  let F := firstFour x
  split
  · exact F.sub_mem (F.add_mem F.one_mem (mem_four x 0 (by decide)))
      (F.mul_mem (natCast_mem F _) h.b_mem)
  exact F.sub_mem (F.sub_mem (F.mul_mem (F.add_mem (natCast_mem F _) F.one_mem) h.b_mem)
    F.one_mem) (mem_four x 0 (by decide))

private theorem pair_mem (r s : ℝ) (w : ℕ → ℝ) (l : ℕ)
    (hr : r ∈ firstFour x) (hs : s ∈ firstFour x)
    (hw : ∀ i : Rigid.Site n, w i.val ∈ firstFour x) (i j : Rigid.Site n) :
    realPair Fin.val r s w l i j ∈ firstFour x := by
  let F := firstFour x
  have hd (k) := F.mul_mem (F.sub_mem (F.mul_mem hr hr) (F.mul_mem hs hs)) (F.inv_mem (hw k))
  simp only [realPair,Matrix.of_apply]
  split
  · exact hd i
  split
  · exact F.one_mem
  split
  · exact F.sub_mem (F.sub_mem (F.mul_mem (ofNat_mem F 2)
      (F.add_mem (F.mul_mem hr hr) (F.mul_mem hs hs))) (F.mul_mem (hw j) (hw j)))
      (F.mul_mem (hd j) (hd j))
  exact F.zero_mem

theorem Matches.H_mem (h : Matches q (pad8 x)) (i j : Rigid.Site n) :
    fieldH Fin.val (dim n) (pad8 x) i j ∈ firstFive x := by
  apply four_le_five
  exact pair_mem _ _ _ _ (firstFour x).one_mem (mem_four x 0 (by decide))
    (fun k => by rw [h.x]; exact h.x_mem k) i j

theorem Matches.G_mem (h : Matches q (pad8 x)) (i j : Rigid.Site n) :
    fieldG Fin.val (dim n) (pad8 x) i j ∈ firstFive x := by
  apply four_le_five
  exact pair_mem _ _ _ _ (mem_four x 1 (by decide)) (mem_four x 2 (by decide))
    (fun k => by rw [realY,h.balance,h.x]; exact (firstFour x).sub_mem h.b_mem (h.x_mem k)) i j

def baseD (q : Rigid.Weights n) (x : Fin 8 → ℝ) (i : Rigid.Site n) :=
  x 3 * q.first.x i ^ 2 + x 4 * q.first.x i

theorem Matches.D_mem (h : Matches q (pad8 x)) (i : Rigid.Site n) :
    baseD q x i ∈ firstFive x := by
  let F := firstFive x
  have h4 : x 4 ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨4,rfl⟩
  have hi := four_le_five x (h.x_mem i)
  rw [baseD,sq]
  exact F.add_mem (F.mul_mem (four_le_five x (mem_four x 3 (by decide))) (F.mul_mem hi hi))
    (F.mul_mem h4 hi)

theorem Matches.D_injective (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (baseD q x) := by
  intro i j hij
  by_contra hne
  have hn : q.first.x i ≠ q.first.x j := q.x_injective.ne hne
  have he : x 4 = -(x 3 * (q.first.x i + q.first.x j)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    unfold baseD at hij
    linear_combination hij
  apply fifth_not_mem hx
  rw [he]
  let F := firstFour x
  exact F.neg_mem (F.mul_mem (mem_four x 3 (by decide)) (F.add_mem (h.x_mem i) (h.x_mem j)))

theorem Matches.second_slope (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    -(2 * x 3 * q.b) - x 4 ≠ 0 := by
  intro he
  apply fifth_not_mem hx
  rw [← sub_eq_zero.mp he]
  let F := firstFour x
  exact F.neg_mem (F.mul_mem (F.mul_mem (ofNat_mem F 2) (mem_four x 3 (by decide))) h.b_mem)

end SynchronousBinary.Tsirelson.AppendixA
