import SynchronousBinary.Tsirelson.HornGrid
import SynchronousBinary.Tsirelson.SmallAtoms

/-! A positive contraction can be rounded inside the given von Neumann
algebra to the prescribed dual grid. Empty spectral bins are retained. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open VonNeumannOrder
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A : Type} [CStarAlgebra A] {D n : ℕ}

namespace Partition

theorem diag_isSelfAdjoint (R : Partition A n) (w : Fin n → ℝ) :
    IsSelfAdjoint (R.diag w) := by
  simp only [IsSelfAdjoint,diag,star_sum,star_smul,star_trivial,
    fun i => (R.proj i).isSelfAdjoint.star_eq]

variable [PartialOrder A] [StarOrderedRing A]

theorem diag_mem (R : Partition A n) {w : Fin n → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) : R.diag w ∈ Set.Icc (0:A) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => smul_nonneg (hw i).1 (R.proj i).nonneg
  · rw [← R.total]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [one_smul] using smul_le_smul_of_nonneg_right (hw i).2 (R.proj i).nonneg

theorem diag_norm_le_one (R : Partition A n) {w : Fin n → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) : ‖R.diag w‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := R.diag_mem hw
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one ha).mpr
    (by rw [map_one]; exact hb)

theorem tail_mem (R : Partition A (D+1)) (τ : A →ₚ[ℂ] ℂ)
    (h1 : τ 1 = 1) (p : Fin D) : R.tail τ p ∈ Set.Icc (0:ℝ) 1 := by
  have hn (i) : 0 ≤ (τ (R.P i)).re :=
    (Complex.nonneg_iff.mp (τ.map_nonneg (R.proj i).nonneg)).1
  have ht : ∑ i, (τ (R.P i)).re = 1 := by
    rw [← Complex.re_sum, ← map_sum,R.total,h1,Complex.one_re]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact hn i
    · exact le_rfl
  · refine le_trans ?_ ht.le
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact hn i

theorem grid_weights (hD : 0 < D) (i : Fin (D+1)) :
    (i.val : ℝ) / D ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

theorem grid_mem (R : Partition A (D+1)) (hD : 0 < D) :
    R.grid ∈ Set.Icc (0:A) 1 := R.diag_mem (grid_weights hD)

theorem grid_norm_le_one (R : Partition A (D+1)) (hD : 0 < D) :
    ‖R.grid‖ ≤ 1 := R.diag_norm_le_one (grid_weights hD)

omit [PartialOrder A] [StarOrderedRing A] in
theorem grid_isSelfAdjoint (R : Partition A (D+1)) : IsSelfAdjoint R.grid :=
  R.diag_isSelfAdjoint _

end Partition

private lemma mesh_sum (j : Fin (D+1)) :
    (∑ i : Fin D, if i.val < j.val then (1:ℝ)/D else 0) = (j.val:ℝ)/D := by
  have h : (Finset.range D).filter (fun n => n < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < j.val then (1:ℝ)/D else 0),
    ← Finset.sum_filter,h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem grid_mesh (N : VonNeumannAlgebra H) {D : ℕ} (hD : 0 < D)
    (x : N.toStarSubalgebra) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ E : Partition N.toStarSubalgebra (D+1), ‖E.grid - x‖ ≤ (1:ℝ)/D := by
  let t := (1:ℝ)/D
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : x ≤ ((D:ℝ)*t) • (1:N.toStarSubalgebra) := by
    rw [show (D:ℝ)*t = 1 by unfold t; field_simp, one_smul]
    exact hx'
  obtain ⟨P,hp,_,hm,hl,hu⟩ := spectral_mesh N D t ht x hx hb
  let s : Stair N.toStarSubalgebra := {
    n := D
    base := 0
    jump := fun _ => t
    nonneg := fun _ => ht
    P := P
    proj := hp
    nested := fun i j h => ((hp j).le_iff_mul_eq_right (hp i)).mp (hm i j h) }
  let E : Partition N.toStarSubalgebra (D+1) :=
    ⟨s.toAtoms.R,s.toAtoms.proj,s.toAtoms.orth,s.toAtoms.total⟩
  have loc (j : Fin (D+1)) : s.toAtoms.loc j = (j.val:ℝ)/D :=
    (zero_add _).trans (mesh_sum j)
  have he : E.grid = ∑ i, t • P i := by
    calc
      E.grid = s.toAtoms.eval := by
        change (∑ j : Fin (D+1), ((j.val:ℝ) / D) • s.toAtoms.R j) =
          ∑ j : Fin (D+1), (s.toAtoms.loc j : ℂ) • s.toAtoms.R j
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [loc,Complex.coe_smul]
      _ = s.X := s.toAtoms_eval
      _ = _ := by simp only [s,Stair.X,stairSum,Complex.coe_smul,zero_smul,zero_add]

  refine ⟨E,?_⟩
  rw [he]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ ht (sub_nonneg.mpr hl)).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  apply sub_le_iff_le_add.mpr
  rw [add_comm _ x]
  exact hu.trans (add_le_add_right (smul_le_smul_of_nonneg_left
    (support_isProjection N x).le_one ht) _)

end SynchronousBinary.Tsirelson.Weighted.Horn

