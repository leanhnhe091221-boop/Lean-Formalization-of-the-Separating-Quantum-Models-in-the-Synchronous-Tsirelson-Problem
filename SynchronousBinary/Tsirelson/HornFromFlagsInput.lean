import SynchronousBinary.Tsirelson.HornFromFlagsProjection

/-! Conversion of the three individual grids to the single weighted
arrangement used in the balancing theorem. The error there is measured
in units of dimension. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {D m : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (E : Fin 3 → Partition A (D+1))

abbrev ThreeGrid (D : ℕ) := Fin 3 × Fin (D+1)

def traceMass (i : ThreeGrid D) : ℝ := (τ ((E i.1).P i.2)).re

theorem traceMass_nonneg (i : ThreeGrid D) : 0 ≤ traceMass τ E i :=
  (Complex.nonneg_iff.mp (τ.map_nonneg ((E i.1).proj i.2).nonneg)).1

omit [StarOrderedRing A] in
theorem traceMass_sum (h1 : τ 1 = 1) : ∑ i, traceMass τ E i = 3 := by
  have he (j : Fin 3) : ∑ a, (τ ((E j).P a)).re = 1 := by
    rw [←Complex.re_sum,←map_sum,(E j).total,h1,Complex.one_re]
  rw [Fintype.sum_prod_type]
  simp only [traceMass,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num

def flagFamily (V : Fin 3 → ℕ → Submodule ℂ H) (i : ThreeGrid D) :=
  V i.1 i.2.val

omit [StarOrderedRing A] [FiniteDimensional ℂ H] in
theorem total_dimension (hD : 0 < D) (hdim : Module.finrank ℂ H = D*m)
    {δ : ℝ} (hmean : 1-δ ≤ ∑ j, ∑ a, (τ ((E j).P a)).re * ((a.val : ℝ) / D))
    (V : Fin 3 → ℕ → Submodule ℂ H)
    (hd : ∀ j p, p ≤ D → Module.finrank ℂ (V j p) = p*m) :
    (Module.finrank ℂ H : ℝ) - δ * D * m ≤
      ∑ i, traceMass τ E i * (Module.finrank ℂ (flagFamily V i) : ℝ) := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h := mul_le_mul_of_nonneg_right hmean (by positivity : (0:ℝ) ≤ D*m)
  rw [hdim,Nat.cast_mul,Fintype.sum_prod_type]
  calc
    _ = (1-δ)*((D:ℝ)*m) := by ring
    _ ≤ _ := h
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [traceMass,flagFamily,hd j a.val (Nat.le_of_lt_succ a.isLt),Nat.cast_mul]
      field_simp

theorem exchange_after_balance (hD : 0 < D) (hm : 0 < m)
    (h1 : τ 1 = 1) (hdim : Module.finrank ℂ H = D*m)
    (V : Fin 3 → ℕ → Submodule ℂ H) (hv : ∀ j, Monotone (V j))
    (hd : ∀ j p, p ≤ D → Module.finrank ℂ (V j p) = p*m)
    {δ : ℝ} (g : H ≃ₗ[ℂ] H)
    (hg : let R : H →L[ℂ] H :=
            (∑ i, traceMass τ E i • ((flagFamily V i).map g.toLinearMap).starProjection) - 1
          (LinearMap.trace ℂ H (R.toLinearMap * R.toLinearMap)).re ≤
            6 * (δ * D * m) * ((∑ i, traceMass τ E i) + 1)) :
    ∃ (d : ℕ) (_ : 0 < d) (B : Fin 3 → Partition (CMatrix d) D),
      (∀ j, Uniform (B j)) ∧
      hsNorm ((∑ j, (B j).diag ((E j).tail τ)) - 1) ≤ Real.sqrt (24 * δ) := by
  apply exchange_of_discrepancy τ E hD hm hdim V hv hd g
  rw [traceMass_sum τ E h1,Fintype.sum_prod_type] at hg
  exact hg.trans_eq (by rw [hdim,Nat.cast_mul]; ring)

end SynchronousBinary.Tsirelson.Weighted.Horn
