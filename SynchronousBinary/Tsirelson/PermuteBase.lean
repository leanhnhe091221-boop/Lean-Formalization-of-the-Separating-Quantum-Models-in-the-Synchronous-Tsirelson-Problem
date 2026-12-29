import SynchronousBinary.Tsirelson.PermutePhysical
import SynchronousBinary.Tsirelson.PermuteRatio

/-! The root action can also be taken to fix the square roots occurring
in the physical symmetries. They belong to the relative algebraic
closure of the field of the first five parameters. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Permute Polynomial
set_option maxHeartbeats 1600000

variable {n : ℕ} {q : Rigid.Weights n} {x : Fin 8 → ℝ}

theorem g_algebraic (F : IntermediateField ℚ ℝ) (p : Rigid.Pair (Rigid.Site n))
    (hu : p.u ∈ F) (hv : p.v ∈ F) (hx : ∀ i, p.x i ∈ F) (i : Rigid.Site n) :
    p.g i ∈ algebraicClosure F ℝ := by
  have hf : p.f i ∈ F := by
    rw [Rigid.Pair.f]
    split
    · exact F.one_mem
    simp only [sq]
    exact F.div_mem (F.sub_mem (F.add_mem (F.mul_mem (hx i) (hx i)) (F.mul_mem hu hu))
      (F.mul_mem hv hv)) (F.mul_mem (F.mul_mem (ofNat_mem F 2) hu) (hx i))
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  have hg : p.g i ^ 2 = 1 - p.f i * p.f i := by
    linear_combination p.circle i
  rw [hg]
  exact isIntegral_algebraMap (x := (⟨_,F.sub_mem F.one_mem (F.mul_mem hf hf)⟩ : F))

theorem Matches.baseOrbit (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    BaseOrbit (eigen q x) x q := by
  let F := (algebraicClosure (firstFive x) ℝ).restrictScalars ℚ
  have hF : firstFive x ≤ F := by
    intro t ht
    exact mem_algebraicClosure_iff.mpr
      (isAlgebraic_algebraMap (A := ℝ) (⟨t,ht⟩ : firstFive x))
  have hi : AlgebraicIndependent F ![x 5,x 6,x 7] :=
    (independent_last_three x hx).algebraicClosure
  have hp : RealFullFix ((F : Set ℝ) ∪ Set.range ![x 5,x 6,x 7]) (eigen q x) := by
    apply real_full_fix_pencil (h.H_reflection hx) (h.G_reflection hx) (edges_cover q)
      (h.D_injective hx) F (fun i => hF (h.D_mem i)) (fun i j => hF (h.H_mem i j))
      (fun i j => hF (h.G_mem i j)) _ hi
    have hbase : (pad8 x) 3 • q.first.D ^ 2 + (pad8 x) 4 • q.first.D = diagonal (baseD q x) := by
      ext i j
      simp only [Rigid.Pair.D,diagonal_pow,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,diagonal_apply,Pi.pow_apply]
      by_cases hij : i = j
      · rw [if_pos hij,if_pos hij,if_pos hij]
        rfl
      simp [hij]
    have he := h.charpoly_eigen
    rw [h.K_eq,hbase] at he
    exact he
  intro π
  obtain ⟨L,s,hs,_,hall⟩ := hp
  obtain ⟨σ,hσ,hfix⟩ := hall π
  refine ⟨L,s,hs,σ,hσ,?_,?_,?_⟩
  · intro i
    apply hfix
    by_cases hlt : i.val < 5
    · exact .inl (hF (IntermediateField.subset_adjoin ℚ _ ⟨⟨i.val,hlt⟩,rfl⟩))
    right
    fin_cases i <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | contradiction
  · intro i
    apply hfix
    left
    apply g_algebraic (firstFive x)
    · change q.u ∈ _
      rw [h.u]
      exact (firstFive x).one_mem
    · change q.v ∈ _
      rw [h.v]
      exact four_le_five x (mem_four x 0 (by decide))
    exact fun k => four_le_five x (h.x_mem k)
  · intro i
    apply hfix
    left
    apply g_algebraic (firstFive x)
    · change q.w ∈ _
      rw [h.w]
      exact four_le_five x (mem_four x 1 (by decide))
    · change q.z ∈ _
      rw [h.z]
      exact four_le_five x (mem_four x 2 (by decide))
    exact fun k => four_le_five x ((firstFour x).sub_mem h.b_mem (h.x_mem k))

end SynchronousBinary.Tsirelson.AppendixA
