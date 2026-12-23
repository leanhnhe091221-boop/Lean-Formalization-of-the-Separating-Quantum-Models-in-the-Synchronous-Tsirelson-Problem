import SynchronousBinary.Shared.Projections.FiniteSpectralResolution
import Mathlib.Tactic.Module

/-! The explicit finite-spectral generator solves the cross-sign commutator
equation. Its skew-adjointness and norm bound are proved from the actual sum. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators
variable {A I : Type*} [CStarAlgebra A] [Fintype I]

lemma block_operator_right (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (i j : I) :
    (e i*U*e j)*operator e ν=ν j • (e i*U*e j) := by
  classical
  rw [mul_assoc,projection_operator e he horth ν j,mul_smul_comm]

lemma block_operator_left (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (i j : I) :
    operator e ν*(e i*U*e j)=ν i • (e i*U*e j) := by
  classical
  rw [←mul_assoc,←mul_assoc,operator_projection e he horth ν i,
    smul_mul_assoc,smul_mul_assoc]

lemma pair_commutator (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (i j : I)
    (hij : ν i≠ν j) :
    ((ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i))*operator e ν-
      operator e ν*((ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i))=
      -(e i*U*e j+e j*U*e i) := by
  have hn : ν i-ν j≠0 := sub_ne_zero.mpr hij
  have hp : (ν i-ν j)⁻¹*(ν i-ν j)=1 := inv_mul_cancel₀ hn
  have hm : (ν i-ν j)⁻¹*(ν j-ν i)= -1 := by
    rw [show ν j-ν i= -(ν i-ν j) by ring,mul_neg,hp]
  calc
    _=(ν i-ν j)⁻¹ •
        ((ν j • (e i*U*e j)-ν i • (e j*U*e i))-
          (ν i • (e i*U*e j)-ν j • (e j*U*e i))) := by
      rw [smul_mul_assoc,mul_smul_comm,←smul_sub,sub_mul,mul_sub,
        block_operator_right e he horth,block_operator_right e he horth,
        block_operator_left e he horth,block_operator_left e he horth]
    _=((ν i-ν j)⁻¹*(ν j-ν i)) • (e i*U*e j)-
        ((ν i-ν j)⁻¹*(ν i-ν j)) • (e j*U*e i) := by module
    _=_ := by rw [hm,hp]; module

theorem sylvester_skewAdjoint (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (ν : I → ℝ) (U : A) (hU : IsSelfAdjoint U) :
    star (sylvester e ν U)= -sylvester e ν U := by
  simp only [sylvester,star_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_smul,star_trivial,star_sub,star_mul,
    (he _).isSelfAdjoint.star_eq,hU.star_eq,mul_assoc]
  module

lemma cross_block_sum (e : I → A) (ν : I → ℝ) (U : A) :
    (∑ i with 0<ν i, ∑ j with ν j<0, (e i*U*e j+e j*U*e i))=
      positiveProjection e ν*U*negativeProjection e ν+
        negativeProjection e ν*U*positiveProjection e ν := by
  simp only [Finset.sum_add_distrib,positiveProjection,negativeProjection,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem sylvester_commutator (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) :
    sylvester e ν U*operator e ν-operator e ν*sylvester e ν U=
      -(positiveProjection e ν*U*negativeProjection e ν+
        negativeProjection e ν*U*positiveProjection e ν) := by
  rw [sylvester,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _=∑ i with 0<ν i, ∑ j with ν j<0, -(e i*U*e j+e j*U*e i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_commutator e he horth ν U i j (ne_of_gt
        (lt_trans (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2))
    _=_ := by simp only [Finset.sum_neg_distrib]; rw [cross_block_sum]

lemma block_norm_le (e : I → A) (he : ∀ i, IsStarProjection (e i)) (U : A) (i j : I) :
    ‖e i*U*e j‖≤‖U‖ := by
  calc
    _≤‖e i‖*‖U‖*‖e j‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _≤1*‖U‖*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le (e i) (he i)) (norm_nonneg _))
      (IsStarProjection.norm_le (e j) (he j)) (norm_nonneg _) (by positivity)
    _=_ := by ring

lemma sylvesterBound_nonneg (ν : I → ℝ) : 0≤sylvesterBound ν := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact inv_nonneg.mpr (sub_nonneg.mpr (le_trans (Finset.mem_filter.mp hj).2.le
    (Finset.mem_filter.mp hi).2.le))

theorem sylvester_norm_le (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (ν : I → ℝ) (U : A) : ‖sylvester e ν U‖≤sylvesterBound ν*‖U‖ := by
  have hb (i j : I) (hi : 0<ν i) (hj : ν j<0) :
      ‖(ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i)‖≤(ν i-ν j)⁻¹*(2*‖U‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
    exact (norm_sub_le _ _).trans ((add_le_add (block_norm_le e he U i j)
      (block_norm_le e he U j i)).trans_eq (by ring))
  calc
    _≤∑ i with 0<ν i, ∑ j with ν j<0, (ν i-ν j)⁻¹*(2*‖U‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun j hj => hb i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    _=_ := by simp only [←Finset.sum_mul,sylvesterBound]; ring

end SynchronousBinary.FiniteSpectral
