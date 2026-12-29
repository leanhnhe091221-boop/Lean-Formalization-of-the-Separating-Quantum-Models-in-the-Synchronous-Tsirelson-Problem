import SynchronousBinary.Tsirelson.SmallSpectralCuts
import SynchronousBinary.Tsirelson.WeightedGraph

/-! Section 4.1. The approximation uses nested projections inside N itself.
For an operator of norm at most B the mesh width is 2B/(n+1). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open Filter VonNeumannOrder
open scoped ComplexOrder CStarAlgebra Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H)

/-- The same ordered list of spectral locations works for all inputs with
the given bound, including when some spectral bins have zero mass. -/
theorem stair_mesh {x : N.toStarSubalgebra} (hx : IsSelfAdjoint x)
    {B : ℝ} (hb : ‖x‖ ≤ B) (n : ℕ) :
    ∃ s : Stair N.toStarSubalgebra, s.n = n+1 ∧ s.base = -B ∧
      (∀ i, s.jump i = 2*B/((n:ℝ)+1)) ∧
      ‖s.X - x‖ ≤ 2*B/((n:ℝ)+1) ∧ |s.base| + ∑ i, s.jump i ≤ 3*B := by
  let t := 2 * B / ((n:ℝ)+1)
  have hb₀ : 0 ≤ B := (norm_nonneg _).trans hb
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : ((n+1:ℕ):ℝ)*t = 2 * B := by
    unfold t
    push_cast
    field_simp
  let y := x + B • (1 : N.toStarSubalgebra)
  have hle := smul_le_smul_of_nonneg_right hb (show (0:N.toStarSubalgebra) ≤ 1 from zero_le_one)
  have hy : 0 ≤ y := by
    have h := hx.neg_algebraMap_norm_le_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hle).trans h)
  have hy' : y ≤ (((n+1:ℕ):ℝ)*t) • (1 : N.toStarSubalgebra) := by
    have h := hx.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    rw [ht', two_mul, add_smul]
    exact add_le_add_left (h.trans hle) _
  obtain ⟨P,hp,_,hm,hl,hu⟩ := spectral_mesh N (n+1) t ht y hy hy'
  let s : Stair N.toStarSubalgebra := {
    n := n+1
    base := -B
    jump := fun _ => t
    nonneg := fun _ => ht
    P := P
    proj := hp
    nested := fun i j h => ((hp j).le_iff_mul_eq_right (hp i)).mp (hm i j h) }
  have he : s.X - x = (∑ i, t • P i) - y := by
    simp only [s, Stair.X, stairSum, Complex.coe_smul, y, neg_smul]
    abel
  refine ⟨s, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · rw [he]
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ ht (sub_nonneg.mpr hl)).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    apply sub_le_iff_le_add.mpr
    rw [add_comm _ y]
    exact hu.trans (add_le_add_right (smul_le_smul_of_nonneg_left
      (support_isProjection N y).le_one ht) _)
  · change |(-B)| + (∑ _i : Fin (n+1), t) ≤ 3*B
    rw [abs_neg, abs_of_nonneg hb₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ht']
    linarith

/-- Norm approximation with a uniform bound on the total absolute weight. -/
theorem stair_approximation {x : N.toStarSubalgebra} (hx : IsSelfAdjoint x) :
    ∃ s : ℕ → Stair N.toStarSubalgebra, Tendsto (fun n => (s n).X) atTop (𝓝 x) ∧
      ∀ n, |(s n).base| + ∑ i, (s n).jump i ≤ 3 * (‖x‖ + 1) := by
  choose s hs using stair_mesh N hx (show ‖x‖ ≤ ‖x‖ + 1 by linarith)
  refine ⟨s, ?_, fun n => (hs n).2.2.2.2⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (hs n).2.2.2.1)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)

end SynchronousBinary.Tsirelson.Weighted
