import SynchronousBinary.Shared.Projections.FiniteSpectralTraceNormalForm
import SynchronousBinary.Shared.Projections.FiniteSpectralCornerSigns
import SynchronousBinary.Shared.Projections.FiniteSpectralTraceCoefficient

/-! The complete finite-spectral positive-part trace expansion, with explicit
radius and cubic bound depending only on the spectral values and trace mass. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped ComplexOrder CStarAlgebra BigOperators

lemma normal_form_trace_value {A I : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype I]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) (hU : IsSelfAdjoint U)
    (t : ℝ) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let K := sylvester e ν U
    let O := crossPart E U
    let C := (1/2:ℝ) • (K*O-O*K)
    (τ (E*(H+t • D+t^2 • C)*E)).re=
      (τ H⁺).re+t*(τ (E*U)).re+t^2*spectralQuadratic τ e ν U := by
  classical
  let E := positiveProjection e ν
  let H := operator e ν
  let D := diagonalPart E U
  let K := sylvester e ν U
  let O := crossPart E U
  let C := (1/2:ℝ) • (K*O-O*K)
  have hE : IsStarProjection E := (sign_projections e he horth hsum ν hν).1
  have hH : H⁺=E*H*E := operator_positive_part e he horth hsum ν hν
  have hD : τ (E*D*E)=τ (E*U) := by
    rw [←TracialPositivePart.projection_pairing_eq_compression τ htr E D hE]
    exact trace_diagonalPart τ htr E U hE
  have hC : (τ (E*C*E)).re=spectralQuadratic τ e ν U := by
    rw [←TracialPositivePart.projection_pairing_eq_compression τ htr E C hE]
    exact normal_form_trace_coefficient τ htr e he horth ν U hU
  change (τ (E*(H+t • D+t^2 • C)*E)).re=_
  rw [mul_add,mul_add,add_mul,add_mul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,map_add,map_add,trace_smul_real,trace_smul_real,
    ←hH,hD]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hC]
  rfl

theorem positive_part_trace_expansion {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I]
    (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → M.toStarSubalgebra) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    0<expansionRadius ν ∧ ∀ t : ℝ, |t|<expansionRadius ν →
      |(τ (operator e ν+t • U)⁺).re-
        ((τ (operator e ν)⁺).re+t*(τ (positiveProjection e ν*U)).re+
          t^2*spectralQuadratic τ e ν U)|≤
        ((τ 1).re*normalFormBound ν)*|t|^3 := by
  classical
  let E := positiveProjection e ν
  let D := diagonalPart E U
  let K := sylvester e ν U
  let O := crossPart E U
  let C := (1/2:ℝ) • (K*O-O*K)
  obtain ⟨hD,hC,hED,hEC,hDn,hCn,herror⟩ :=
    positive_part_normal_form M τ htr e he horth hsum ν hν U hU hUnorm
  change IsSelfAdjoint D at hD
  change IsSelfAdjoint C at hC
  refine ⟨expansionRadius_pos ν,?_⟩
  intro t ht
  have hb := herror t (normal_perturbation_small ν D C hDn hCn t ht).1
  have hp := normal_form_positive_part e he horth hsum ν hν D C hD hC hED hEC hDn hCn t ht
  change (operator e ν+t • D+t^2 • C)⁺=_ at hp
  change |(τ (operator e ν+t • U)⁺).re-(τ (operator e ν+t • D+t^2 • C)⁺).re|≤_ at hb
  rw [hp,normal_form_trace_value τ htr e he horth hsum ν hν U hU t] at hb
  exact hb

end SynchronousBinary.FiniteSpectral
