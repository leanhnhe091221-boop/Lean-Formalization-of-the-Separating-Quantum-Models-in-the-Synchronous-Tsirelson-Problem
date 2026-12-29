import SynchronousBinary.Tsirelson.LocalChartForward
import SynchronousBinary.Tsirelson.LocalChartQuadratic
import SynchronousBinary.Tsirelson.DualObjective

/-! Uniform Taylor estimates on each bounded ball of traceless tangents. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

open Matrix

private theorem common_bound (U : Mat5) (hU : Uᵀ * U = 1) (h : Fin 4 → Mat5)
    (R : ℝ) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ {A : Type} [CStarAlgebra A] {E : Ix → Ix → A}
      (d : Coords E) (X : A), ‖X‖ ≤ R →
      (∀ i, ‖d.base (h i)‖ ≤ B) ∧ (∀ i, ‖d.vel (eigenVelocity U hU) X i‖ ≤ B) := by
  let b := fun i => ∑ j, ∑ k, |h i j k|
  let m := fun i => mass ((eigenBlock U hU).velocity i)
  have hb (i) : 0 ≤ b i := by unfold b; positivity
  have hm (i) : 0 ≤ m i := by unfold m mass; positivity
  refine ⟨1 + (∑ i, b i) + ∑ i, m i * R,?_,?_⟩
  · unfold b m mass
    positivity
  intro A _ E d X hX
  constructor
  · intro i
    exact (d.base_bound (h i)).trans <|
      (Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)).trans <|
      (le_add_of_nonneg_left zero_le_one).trans <|
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hm j) hR.le)
  · intro i
    exact (d.vel_bound U hU X i).trans <|
      (mul_le_mul_of_nonneg_left hX (hm i)).trans <|
      (Finset.single_le_sum (f := fun j => m j * R)
        (fun j _ => mul_nonneg (hm j) hR.le) (Finset.mem_univ i)).trans <|
      le_add_of_nonneg_left (add_nonneg zero_le_one <| Finset.sum_nonneg fun j _ => hb j)

theorem chart_expansion (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i) (p : Rank)
    (κ : Ix → ℝ) (U : Mat5) (hU : Uᵀ * U = 1)
    (hs : ∀ i, Commute (chartResidual K (eigenTuple U) (diagonal (fun i => κ (p i))) i)
      (eigenTuple U i)) (R H : ℝ) (hR : 0 < R) (hH : 0 < H) :
    ∃ c C : ℝ, ∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      {E : Ix → Ix → A} (d : Coords E) (θ : A →ₚ[ℂ] ℂ), θ 1 = 1 →
      (∀ a b, θ (a*b) = θ (b*a)) → ∀ (S : Fin 4 → A) (X : A) (t : ℝ),
      0 < t → t ≤ 1 → ‖X‖ ≤ R → Symmetries S → (∑ i, S i) = affine (4/5) t X →
      (∀ i, ‖S i - d.base (eigenTuple U i) - t • d.vel (eigenVelocity U hU) X i‖ ≤
        H * (t * ‖X‖)^2) →
      Expansion K p κ (chartForm K (eigenTuple U) (diagonal (fun i => κ (p i)))
        (eigenVelocity U hU)) θ c C t S E X := by
  let s := eigenTuple U
  let L := diagonal (fun i => κ (p i))
  let h := chartResidual K s L
  let v := eigenVelocity U hU
  obtain ⟨B,hB,hb⟩ := common_bound U hU h R hR
  obtain ⟨C,hC⟩ := objective_estimate K hK B (H * R^2) hB (by positivity)
  refine ⟨(∑ i, ∑ j, K i j * ((s i * s j).trace/5))/2,C,?_⟩
  intro A _ _ _ E d θ hθ cyc S X t ht ht' hX hS hsum hd
  have hD (i) : ‖S i - d.base (s i) - t • d.vel v X i‖ ≤ H * R^2 * t^2 := by
    refine (hd i).trans ?_
    rw [mul_pow]
    calc
      _ ≤ H * (t^2 * R^2) := by gcongr
      _ = _ := by ring
  have he := hC θ hθ cyc (fun i => d.base (s i)) S (d.vel v X) (fun i => d.base (h i))
    (d.base L) t ht ht' (d.symmetries_base U hU) hS (d.base_residual K s L)
    (fun i => d.base_commute _ _ (hs i)) (hb d X hX).1 (hb d X hX).2 hD
  have heq : (∑ i, S i) - (∑ i, d.base (s i)) = t • X := by
    rw [hsum,d.base_sum U hU,affine,Complex.coe_smul,Complex.coe_smul,add_sub_cancel_left]
  rw [heq,mul_smul_comm,real_trace_smul, d.base_value θ cyc s K hθ] at he
  have hL : (θ (d.base L * X)).re = slope p κ θ (units E X) := d.slope_eq θ cyc p κ X
  rw [hL] at he
  unfold Expansion
  rw [← d.quadratic θ cyc K s L v X]
  exact he

end SynchronousBinary.Tsirelson.Dual.Clusters
