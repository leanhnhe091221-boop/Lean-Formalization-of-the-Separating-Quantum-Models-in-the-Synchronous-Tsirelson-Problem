import SynchronousBinary.Four.Approximation.FourPolynomialGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The literal root-growth limit for generic stationary projection tuples. -/
noncomputable section
namespace SynchronousBinary.FourGraded
open Filter Topology

theorem polynomial_bound_root_limit :
    Tendsto (fun n : ℕ => ((8 : ℝ)*((n : ℝ)+1)^4)^((1 : ℝ)/n)) atTop (𝓝 1) := by
  have hc : Tendsto (fun n : ℕ => (8 : ℝ)^((1 : ℝ)/n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl (by norm_num))
  have hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)^((4 : ℝ)/n)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add 4 1 (-1) zero_ne_one).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h
  convert hc.mul hp using 1
  · ext n
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    congr 2
    simp [div_eq_mul_inv]
  · norm_num

theorem wordSpace_finrank_pos {L A : Type*} [Field L] [Ring A] [Nontrivial A]
    [Algebra L A] (P : Fin 4 → A) (n : ℕ) :
    1 ≤ Module.finrank L (FourWordSpan.wordSpace (K := L) P n) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  have h1 : (1 : A) ∈ FourWordSpan.wordSpace (K := L) P n :=
    Submodule.subset_span ⟨[],by simp,by simp [FourWordSpan.wordValue]⟩
  rw [h] at h1
  simp at h1

theorem generic_stationary_subexponential_growth {L A : Type*}
    [Field L] [Ring A] [Nontrivial A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (a : Fin 6 → L) (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, MvPolynomial.aeval a (sixCoefficients i j) • P j)) :
    Tendsto (fun n : ℕ =>
      (Module.finrank L (FourWordSpan.wordSpace (K := L) P n) : ℝ)^((1 : ℝ)/n))
      atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds polynomial_bound_root_limit
  · intro n
    apply Real.one_le_rpow
    · exact_mod_cast wordSpace_finrank_pos (L := L) P n
    · positivity
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast generic_stationary_polynomial_growth P hP a ha hc n

end SynchronousBinary.FourGraded
