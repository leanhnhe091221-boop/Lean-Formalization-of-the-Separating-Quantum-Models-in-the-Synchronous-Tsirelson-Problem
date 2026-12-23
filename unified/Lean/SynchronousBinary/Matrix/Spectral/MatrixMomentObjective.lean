import SynchronousBinary.Shared.Projections.ProjectionMomentError
import SynchronousBinary.Shared.Projections.ProjectionCornerMatrices

/-! Transfer separating linear bounds from normalized matrix models to compressed moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I]

def momentObjective (c : I → I → ℝ) (m : Moments I) : ℝ := ∑ i, ∑ j, c i j*m i j

def coefficientMass (c : I → I → ℝ) : ℝ := ∑ i, ∑ j, |c i j|

lemma coefficientMass_nonneg (c : I → I → ℝ) : 0 ≤ coefficientMass c :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

lemma momentObjective_error_le (c : I → I → ℝ) (x y : Moments I) (B : ℝ)
    (h : ∀ i j, |x i j-y i j| ≤ B) :
    |momentObjective c x-momentObjective c y| ≤ coefficientMass c*B := by
  simp only [momentObjective,coefficientMass,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, |c i j*(x i j-y i j)| := by
      simp only [mul_sub]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |c i j| * B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

def cutEnergy {d : ℕ} (P : I → CMatrix d) (E : CMatrix d) : ℝ :=
  ∑ i, rectHSNorm 1 (E*P i-P i*E)^2

lemma cutEnergy_nonneg {d : ℕ} (P : I → CMatrix d) (E : CMatrix d) : 0 ≤ cutEnergy P E :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma compression_pair_error_uniform {d : ℕ} (P : I → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (E : CMatrix d) (hE : IsStarProjection E)
    (t : ℝ) (ht : 0<t) (i j : I) :
    |(P i*P j*E).trace.re-(matrixHalfProjection (E*P i*E)*matrixHalfProjection (E*P j*E)).trace.re| ≤
      t*rectHSNorm 1 E^2+cutEnergy P E/t := by
  have hi : rectHSNorm 1 (E*P i-P i*E)^2 ≤ cutEnergy P E :=
    Finset.single_le_sum (fun k _ => sq_nonneg (rectHSNorm 1 (E*P k-P k*E))) (Finset.mem_univ i)
  have hj : rectHSNorm 1 (E*P j-P j*E)^2 ≤ cutEnergy P E :=
    Finset.single_le_sum (fun k _ => sq_nonneg (rectHSNorm 1 (E*P k-P k*E))) (Finset.mem_univ j)
  refine (rounded_compression_pair_error_quadratic hE (hP i) (hP j) t ht).trans
    (add_le_add le_rfl ?_)
  apply (div_le_div_iff₀ (show 0<2*t by positivity) ht).mpr
  nlinarith

theorem compressed_objective_le {d : ℕ} (c : I → I → ℝ) (r : ℝ)
    (hr : ∀ m : Moments I, MatrixRealizable m → momentObjective c m ≤ r)
    (P : I → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    (E : CMatrix d) (hE : IsStarProjection E) (t : ℝ) (ht : 0<t) :
    momentObjective c (fun i j => (P i*P j*E).trace.re) ≤
      r*rectHSNorm 1 E^2+coefficientMass c*(t*rectHSNorm 1 E^2+cutEnergy P E/t) := by
  classical
  by_cases he : E=0
  · subst E
    simp [momentObjective,cutEnergy]
  let F (i : I) := matrixHalfProjection (E*P i*E)
  have hF (i : I) : IsStarProjection (F i) := matrixHalfProjection_isStarProjection _
  have hFE (i : I) : F i ≤ E := ((hF i).le_iff_mul_eq_left hE).mpr
    (rounded_compression_supported hE (hP i))
  have hmodel := corner_projection_moments_realizable E hE he F hF hFE
  have hb := hr _ hmodel
  have hpos : 0<E.trace.re := by
    obtain ⟨n,hn,G,hGi,hGf,htrace⟩ := exists_projection_frame hE he
    rw [htrace,Complex.natCast_re]
    exact Nat.cast_pos.mpr hn
  have hdiv : momentObjective c (fun i j => (F i*F j).trace.re/E.trace.re) =
      momentObjective c (fun i j => (F i*F j).trace.re)/E.trace.re := by
    simp only [momentObjective,← mul_div_assoc,← Finset.sum_div]
  rw [hdiv] at hb
  have hb' := (div_le_iff₀ hpos).mp hb
  rw [← projection_hs_norm_sq hE] at hb'
  have herr := momentObjective_error_le c (fun i j => (P i*P j*E).trace.re)
    (fun i j => (F i*F j).trace.re) (t*rectHSNorm 1 E^2+cutEnergy P E/t)
    (compression_pair_error_uniform P hP E hE t ht)
  linarith [(le_abs_self _).trans herr]

end SynchronousBinary.MatrixAnalysis
