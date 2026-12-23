import SynchronousBinary.Shared.Analysis.HomogeneousNormalWords
import SynchronousBinary.Four.Approximation.FourCentralGrowth
import SynchronousBinary.Four.Approximation.FourComplexSpecialization

/-! The paper's sharp quadratic bound for equal-weight homogeneous degrees. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K : Type*} [Field K]

theorem zeroSumDegree_le_degreeNormalSpace (k : ℕ) :
    zeroSumDegree (K := K) k ≤ degreeNormalSpace (K := K)
      (zeroSumGenerator 0) (zeroSumGenerator 1) (zeroSumGenerator 2) k := by
  unfold zeroSumDegree universalDegree
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change zeroSumMap (project (equalCoefficients K) (letterWord K w)) ∈
    degreeNormalSpace (K := K) (zeroSumGenerator 0) (zeroSumGenerator 1) (zeroSumGenerator 2) k
  rw [← zeroSumGenerator_word]
  have he : (zeroSumGenerator (K := K)) =
      ![zeroSumGenerator 0,zeroSumGenerator 1,zeroSumGenerator 2,zeroSumGenerator 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he, ← hw]
  exact four_word_mem_degreeNormalSpace _ _ _ _
    (zeroSumGenerator_square 0) (zeroSumGenerator_square 1)
    (zeroSumGenerator_square 2) (zeroSumGenerator_square 3) zeroSumGenerator_sum w

theorem zeroSumDegree_finrank_sharp (k : ℕ) :
    Module.finrank K (zeroSumDegree (K := K) k) ≤ 2*k+1 :=
  (Submodule.finrank_mono (zeroSumDegree_le_degreeNormalSpace (K := K) k)).trans
    (degreeNormalSpace_finrank_le _ _ _ k)

theorem equalWeight_degree_sharp (k : ℕ) :
    Module.finrank K (universalDegree (equalCoefficients K) k) ≤ (k+1)^2 := by
  induction k with
  | zero =>
    rw [← degreeQuotient_finrank_universal, degreeQuotient_low_degree _ 0 (by omega)]
    norm_num
  | succ k ih =>
    have h := (universalDegree_succ_finrank_le (K := K) k).trans
      (Nat.add_le_add (zeroSumDegree_finrank_sharp (K := K) (k+1)) ih)
    nlinarith

theorem paper_equal_weights_degree_sharp (k : ℕ) :
    Module.finrank ℂ (universalDegree (sixWeights (fun _ : Fin 6 => (1 : ℂ))) k) ≤
      (k+1)^2 := by
  have he := universalDegree_finrank_eq_of_offDiagonal
    (sixWeights (fun _ : Fin 6 => (1 : ℂ))) (equalCoefficients ℂ) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [sixWeights, equalCoefficients]) k
  rw [he]
  exact equalWeight_degree_sharp k

end SynchronousBinary.FourGraded
