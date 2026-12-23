import SynchronousBinary.Shared.Projections.FiniteSpectralSylvester
import SynchronousBinary.Shared.Projections.ProjectionBlockSplitting
import SynchronousBinary.Shared.Analysis.UnitaryPerturbationTaylor

/-! Actual first and second Sylvester generators for finite spectral data.
The second generator removes precisely the remaining cross-sign quadratic term. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators
variable {A I : Type*} [CStarAlgebra A] [Fintype I]

lemma projection_positive (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (i : I) :
    e i*positiveProjection e ν=if 0<ν i then e i else 0 := by
  classical
  simpa only [positiveProjection,Finset.mem_filter,Finset.mem_univ,true_and] using
    projection_sum e he horth (Finset.univ.filter (fun j => 0<ν j)) i

lemma positive_projection (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (i : I) :
    positiveProjection e ν*e i=if 0<ν i then e i else 0 := by
  classical
  have hE : IsStarProjection (positiveProjection e ν) := sum_projection e he horth _
  have h := congrArg star (projection_positive e he horth ν i)
  by_cases hi : 0<ν i <;>
    simpa only [hi,if_true,if_false,star_mul,hE.isSelfAdjoint.star_eq,
      (he i).isSelfAdjoint.star_eq,star_zero] using h

theorem sylvester_cross_identity (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) :
    positiveProjection e ν*sylvester e ν U+sylvester e ν U*positiveProjection e ν=
      sylvester e ν U := by
  let E := positiveProjection e ν
  change E*sylvester e ν U+sylvester e ν U*E=sylvester e ν U
  simp only [sylvester,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' : ¬0<ν j := not_lt_of_ge (Finset.mem_filter.mp hj).2.le
  have hEi : E*e i=e i := (positive_projection e he horth ν i).trans (if_pos hi')
  have hiE : e i*E=e i := (projection_positive e he horth ν i).trans (if_pos hi')
  have hEj : E*e j=0 := (positive_projection e he horth ν j).trans (if_neg hj')
  have hjE : e j*E=0 := (projection_positive e he horth ν j).trans (if_neg hj')
  have hEA : E*(e i*U*e j)=e i*U*e j := by rw [←mul_assoc,←mul_assoc,hEi]
  have hEB : E*(e j*U*e i)=0 := by rw [←mul_assoc,←mul_assoc,hEj,zero_mul,zero_mul]
  have hAE : (e i*U*e j)*E=0 := by rw [mul_assoc,hjE,mul_zero]
  have hBE : (e j*U*e i)*E=e j*U*e i := by rw [mul_assoc,hiE]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hEA,hEB,hAE,hBE]
  module

theorem sylvester_cross_commutator (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) :
    sylvester e ν U*operator e ν-operator e ν*sylvester e ν U=
      -crossPart (positiveProjection e ν) U := by
  classical
  have hs := (sign_projections e he horth hsum ν hν).2.2.1
  have hn : negativeProjection e ν=1-positiveProjection e ν := by rw [←hs]; abel
  rw [sylvester_commutator e he horth ν U,hn]
  rfl

theorem two_stage_generators (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let O := crossPart E U
    let K := sylvester e ν U
    let L := sylvester e ν (K*D-D*K)
    let C := (1/2:ℝ) • (K*O-O*K)
    IsStarProjection E ∧ IsSelfAdjoint H ∧ IsSelfAdjoint D ∧ IsSelfAdjoint C ∧
      D+O=U ∧ E*D=D*E ∧ E*C=C*E ∧ star K= -K ∧ star L= -L ∧
      K*H-H*K= -O ∧ L*H-H*L= -(K*D-D*K) ∧
      ‖K‖≤sylvesterBound ν ∧ ‖L‖≤4*(sylvesterBound ν)^2 ∧ ‖D‖≤2 := by
  classical
  dsimp only
  let E := positiveProjection e ν
  let D := diagonalPart E U
  let O := crossPart E U
  let K := sylvester e ν U
  have hE : IsStarProjection E := (sign_projections e he horth hsum ν hν).1
  have hD : IsSelfAdjoint D := diagonalPart_selfAdjoint E U hE hU
  have hO : IsSelfAdjoint O := crossPart_selfAdjoint E U hE hU
  have hK := sylvester_skewAdjoint e he ν U hU
  have hKD : IsSelfAdjoint (K*D-D*K) := UnitaryConjugation.commutator_selfAdjoint K D hK hD
  have hED := diagonalPart_commutes E U hE
  have hEK := sylvester_cross_identity e he horth ν U
  have hEO := crossPart_identity E U hE
  have hEC := cross_commutator_commutes E K O hEK hEO
  have hcross : crossPart E (K*D-D*K)=K*D-D*K :=
    crossPart_eq_of_identity E _ hE (cross_commutator_diagonal E K D hEK hED)
  have hS := sylvesterBound_nonneg ν
  have hKnorm : ‖K‖≤sylvesterBound ν := by
    exact (sylvester_norm_le e he ν U).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hUnorm (sylvesterBound_nonneg ν))
  have hDnorm : ‖D‖≤2 := (diagonalPart_norm_le E U hE).trans (by linarith)
  refine ⟨hE,operator_selfAdjoint e he ν,hD,?_,diagonal_add_cross E U,hED,?_,hK,
    sylvester_skewAdjoint e he ν _ hKD,sylvester_cross_commutator e he horth hsum ν hν U,
    ?_,hKnorm,?_,hDnorm⟩
  · change star ((1/2:ℝ) • (K*O-O*K))=(1/2:ℝ) • (K*O-O*K)
    rw [star_smul,star_trivial,(UnitaryConjugation.commutator_selfAdjoint K O hK hO).star_eq]
  · simpa only [mul_smul_comm,smul_mul_assoc] using congrArg ((1/2:ℝ) • ·) hEC
  · rw [sylvester_cross_commutator e he horth hsum ν hν (K*D-D*K),hcross]
  · calc
      _≤sylvesterBound ν*‖K*D-D*K‖ := sylvester_norm_le e he ν _
      _≤sylvesterBound ν*(2*‖K‖*‖D‖) := mul_le_mul_of_nonneg_left
        (UnitaryConjugation.commutator_norm_le K D) (sylvesterBound_nonneg ν)
      _≤sylvesterBound ν*(2*sylvesterBound ν*2) := by
        gcongr
      _=_ := by ring

end SynchronousBinary.FiniteSpectral
