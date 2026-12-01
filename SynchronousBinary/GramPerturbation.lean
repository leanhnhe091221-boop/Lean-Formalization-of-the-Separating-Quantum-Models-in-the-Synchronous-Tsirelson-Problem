import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary
open scoped BigOperators

theorem gram_perturbation_positive {p : ℕ} (hp : 0<p)
    (A : Fin p → Fin p → ℝ) (α : ℝ) (hα : 0<α)
    (hA : ∀ i j, |A i j-(if i=j then α else 0)|≤α/(2*p))
    (c : Fin p → ℝ) (hc : c≠0) :
    0<∑ i, ∑ j, c i*c j*A i j := by
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have hsum : 0<∑ i, (c i)^2 := by
    apply (Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (c i))).2
    have hex : ∃ i, c i≠0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hprod : (∑ i, ∑ j, |c i*c j|)≤(p:ℝ)*∑ i, (c i)^2 := by
    calc
      _ = (∑ i, |c i|)^2 := by simp_rw [abs_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
      _ ≤ (p:ℝ)*∑ i, (c i)^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|))
  have herr : |∑ i, ∑ j, c i*c j*(A i j-(if i=j then α else 0))|≤
      α/2*(∑ i, (c i)^2) := by
    calc
      _ ≤ ∑ i, |∑ j, c i*c j*(A i j-(if i=j then α else 0))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |c i*c j*(A i j-(if i=j then α else 0))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |c i*c j| * (α/(2*p)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)
      _ = (∑ i, ∑ j, |c i*c j|)*(α/(2*p)) := by simp_rw [Finset.sum_mul]
      _ ≤ ((p:ℝ)*∑ i, (c i)^2)*(α/(2*p)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = α/2*(∑ i, (c i)^2) := by field_simp
  have hid : (∑ i, ∑ j, c i*c j*(if i=j then α else 0))=α*∑ i, (c i)^2 := by
    simp [mul_ite, ← Finset.mul_sum, sq, mul_comm]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at herr
  rw [hid] at herr
  have := (abs_le.mp herr).1
  nlinarith

end SynchronousBinary
