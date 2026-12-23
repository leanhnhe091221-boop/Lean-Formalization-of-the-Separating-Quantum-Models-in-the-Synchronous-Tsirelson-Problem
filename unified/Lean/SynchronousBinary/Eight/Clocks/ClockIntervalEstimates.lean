import SynchronousBinary.Eight.Clocks.ClockIntervalPoincare
import SynchronousBinary.Eight.Clocks.ClockSubspaceDistance

/-! Both estimates of Lemma eight-interval for explicit clock and partition projections. -/
noncomputable section
namespace SynchronousBinary.ClockInterval
open ClockCoordinates
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma interior_energy_bound (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (b : ℝ) (hinterior : ∀ i, i≠P.first (P.label i) → b ≤ 1-x i)
    (u : Space (Fin (n+1)) H) (hu : q x (Equiv.refl _) u=0) :
    b*(∑ i with i≠P.first (P.label i), ‖u (Sum.inl ((finRotate (n+1)).symm i))-u (Sum.inl i)‖^2) ≤
      2*‖q x (finRotate (n+1)).symm u‖^2 := by
  classical
  rw [shifted_kernel_norm x hx hx1 _ u hu]
  calc
    _ = ∑ i with i≠P.first (P.label i), b*‖u (Sum.inl ((finRotate (n+1)).symm i))-u (Sum.inl i)‖^2 :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ i with i≠P.first (P.label i), (1-x i)*‖u (Sum.inl ((finRotate (n+1)).symm i))-u (Sum.inl i)‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hinterior i (Finset.mem_filter.mp hi).2) (sq_nonneg _)
    _ ≤ ∑ i, (1-x i)*‖u (Sum.inl ((finRotate (n+1)).symm i))-u (Sum.inl i)‖^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact mul_nonneg (sub_nonneg.mpr (hx1 i)) (sq_nonneg _)
    _ = _ := by ring

/-- Full interval estimates, including arbitrary complete complex Hilbert multiplicities. -/
theorem interval_estimates (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (a b : ℝ) (hb : 0 < b)
    (hstart : ∀ j, 1-x (P.first j) ≤ a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b ≤ 1-x i) :
    let D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H := ClockSubspace.projection P.label x
    IsStarProjection D ∧
    (∀ u, D u=u → ‖q x (finRotate (n+1)).symm u‖^2 ≤ 2*a*‖u‖^2) ∧
    (∀ u, q x (Equiv.refl _) u=0 →
      ‖u-D u‖^2 ≤ (4*(n+1:ℝ)^2/b)*‖q x (finRotate (n+1)).symm u‖^2) := by
  refine ⟨ClockSubspace.projection_isStarProjection P.label P.surjective x hx hx1,?_,?_⟩
  · intro u hu
    have ha : 0 ≤ a := (sub_nonneg.mpr (hx1 (P.first (P.label 0)))).trans (hstart _)
    apply ClockSubspace.projection_small_jump_bound P.label x hx hx1 _ a ha _ u hu
    intro i hi
    have he : i=P.first (P.label i) := by
      by_contra hn
      exact hi (P.predecessor_label i hn)
    rw [he]
    exact hstart _
  · intro u hu
    have hd := ClockSubspace.distance_bound_by_horizontal_error P.label P.surjective x hx hx1 u hu
      (fun j => u (Sum.inl (P.first j)))
    have hp := interval_poincare P (fun i => u (Sum.inl i))
    have he := interior_energy_bound P x hx hx1 b hinterior u hu
    have hd' : ‖u-ClockSubspace.projection P.label x u‖^2 ≤ 2*(n+1:ℝ)^2*
        ∑ i with i≠P.first (P.label i), ‖u (Sum.inl ((finRotate (n+1)).symm i))-u (Sum.inl i)‖^2 := by
      nlinarith
    change ‖u-ClockSubspace.projection P.label x u‖^2 ≤ _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).mpr
    have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(n+1:ℝ)^2)
    have hdist := mul_le_mul_of_nonneg_right hd' hb.le
    nlinarith

end SynchronousBinary.ClockInterval
