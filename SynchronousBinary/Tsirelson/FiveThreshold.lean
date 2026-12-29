import SynchronousBinary.Tsirelson.FiveComparison
import SynchronousBinary.Tsirelson.ThresholdConclusion

/-! Theorem 5.1 of the v3 manuscript. The transfer is uniform over the
two allowed tracial classes and only assumes approximation on the specified
positive affine locus. Neither the five-cycle obstruction nor any separation
is used to discharge the hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SynchronousBinary.Tsirelson

/-- The pointwise comparison underlying (5.2), with actual matrix ultraproducts. -/
theorem threshold_comparison (S : Five.Source) (hS : Five.Allowed S) (ht : Five.Tests S)
    {n : ℕ} (hn : 1 ≤ n) (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (b : Fin 4 → ℝ) (a c L : ℝ)
    (hp : Five.slope A B D x g d 0 = -a)
    (hc : Five.slope A B D x g d 1 - 2 * Five.slope A B D x g d 0 = c)
    (ha : 0 < a) (hy : Monotone (Five.thresholds n a (b 0) L c)) :
    ∀ z ∈ Five.values S (Five.coeff A B D x g d) b a (Five.thresholds n a (b 0) L c),
    ∃ w ∈ Five.values Five.matrixProducts (Five.coeff A B D x g d) b a
      (Five.thresholds n a (b 0) L c), w ≤ z :=
  Five.transfer Threshold.Physical.physical_input_five hS ht hn A B D x g d hx hg hd
    b a c L hp hc ha hy

/-- Theorem 5.1. A, B, D give the entries of the real symmetric two by two
matrix, g and d are the two additional positive sites, c = tₕ − 2tₚ. -/
theorem theorem_5_1 (S : Five.Source) (hS : Five.Allowed S) (ht : Five.Tests S)
    {n : ℕ} (hn : 1 ≤ n) (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (b : Fin 4 → ℝ) (a c L : ℝ)
    (hp : Five.slope A B D x g d 0 = -a)
    (hc : Five.slope A B D x g d 1 - 2 * Five.slope A B D x g d 0 = c)
    (ha : 0 < a) (hy : Monotone (Five.thresholds n a (b 0) L c)) :
    sInf (Five.values S (Five.coeff A B D x g d) b a (Five.thresholds n a (b 0) L c)) =
      sInf (Five.values Five.matrixProducts (Five.coeff A B D x g d) b a
        (Five.thresholds n a (b 0) L c)) :=
  Five.infima_of_comparison _ _ _ _ hS
    (threshold_comparison S hS ht hn A B D x g d hx hg hd b a c L hp hc ha hy)

end SynchronousBinary.Tsirelson
