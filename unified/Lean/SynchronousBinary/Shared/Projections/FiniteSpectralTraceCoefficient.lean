import SynchronousBinary.Shared.Projections.SpectralCoefficientTrace

/-! The actual normal-form quadratic trace equals the spectral weighted block-square sum. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]

lemma trace_sylvester_commutator (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (hU : IsSelfAdjoint U) :
    τ (positiveProjection e ν*(sylvester e ν U*U-U*sylvester e ν U))=
      ∑ i with 0<ν i, ∑ j with ν j<0,
        ((ν i-ν j)⁻¹:ℝ)*2*τ (star (e i*U*e j)*(e i*U*e j)) := by
  simp only [sylvester,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact spectral_pair_trace τ htr e he horth ν U hU i j
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem normal_form_trace_coefficient (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (hU : IsSelfAdjoint U) :
    let E := positiveProjection e ν
    let K := sylvester e ν U
    let O := crossPart E U
    let C := (1/2:ℝ) • (K*O-O*K)
    (τ (E*C)).re=spectralQuadratic τ e ν U := by
  classical
  let E := positiveProjection e ν
  let K := sylvester e ν U
  let O := crossPart E U
  let D := diagonalPart E U
  have hE : IsStarProjection E := sum_projection e he horth _
  have hEK : E*K+K*E=K := sylvester_cross_identity e he horth ν U
  have hED : E*D=D*E := diagonalPart_commutes E U hE
  have hz : τ (E*(K*D-D*K))=0 := trace_cross_corner_zero τ htr E _ hE
    (cross_commutator_diagonal E K D hEK hED)
  have hDO : D+O=U := diagonal_add_cross E U
  have hsplit : K*U-U*K=(K*D-D*K)+(K*O-O*K) := by
    calc
      _=K*(D+O)-(D+O)*K := by rw [hDO]
      _=_ := by noncomm_ring
  have ht : τ (E*(K*U-U*K))=τ (E*(K*O-O*K)) := by
    rw [hsplit,mul_add,map_add,hz,zero_add]
  change (τ (E*((1/2:ℝ) • (K*O-O*K)))).re=spectralQuadratic τ e ν U
  rw [mul_smul_comm,trace_smul_real,←ht]
  change (((1/2:ℝ):ℂ)*τ (positiveProjection e ν*(sylvester e ν U*U-U*sylvester e ν U))).re=_
  rw [trace_sylvester_commutator τ htr e he horth ν U hU]
  simp only [spectralQuadratic,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero]
  ring

end SynchronousBinary.FiniteSpectral
