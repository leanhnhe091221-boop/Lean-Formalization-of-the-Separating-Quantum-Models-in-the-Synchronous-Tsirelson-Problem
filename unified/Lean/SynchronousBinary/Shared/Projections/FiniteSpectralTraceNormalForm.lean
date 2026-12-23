import SynchronousBinary.Shared.Projections.FiniteSpectralNormalForm
import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace
import SynchronousBinary.Shared.Traces.TracialUnitaryInvariance

/-! Uniform positive-part trace approximation by the actual same-sign quadratic
normal form. Its corner signs and explicit spectral trace coefficient are separate. -/
noncomputable section
open scoped ComplexOrder CStarAlgebra BigOperators

namespace SynchronousBinary.UnitaryConjugation
open NormedSpace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma orbit_selfAdjoint (K X : A) (hK : star K= -K) (hX : IsSelfAdjoint X) (t : ℝ) :
    IsSelfAdjoint (orbit K X t) := by
  have hs : star (exp (t • K))=exp (t • (-K)) := by
    rw [star_exp,star_smul,star_trivial,hK,smul_neg]
  simpa only [hs,orbit] using hX.conjugate (exp (t • K))

lemma orbit_positive_part_trace (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (K X : A) (hK : star K= -K) (hX : IsSelfAdjoint X) (t : ℝ) :
    τ (orbit K X t)⁺=τ X⁺ := by
  let u : unitary A := ⟨exp (t • K),exp_unitary K hK t⟩
  have hs : star (exp (t • K))=exp (t • (-K)) := by
    rw [star_exp,star_smul,star_trivial,hK,smul_neg]
  have h := TracialPositivePart.positive_part_trace_conjugate τ htr u X hX
  change τ ((exp (t • K)*X*star (exp (t • K)))⁺)=τ X⁺ at h
  simpa only [hs,orbit] using h

end SynchronousBinary.UnitaryConjugation

namespace SynchronousBinary.FiniteSpectral
open UnitaryConjugation VonNeumannOrder
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I]

theorem positive_part_normal_form (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → M.toStarSubalgebra) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let K := sylvester e ν U
    let O := crossPart E U
    let C := (1/2:ℝ) • (K*O-O*K)
    IsSelfAdjoint D ∧ IsSelfAdjoint C ∧ E*D=D*E ∧ E*C=C*E ∧
      ‖D‖≤2 ∧ ‖C‖≤3*sylvesterBound ν ∧
      ∀ t : ℝ, |t|≤1 →
        |(τ (H+t • U)⁺).re-(τ (H+t • D+t^2 • C)⁺).re|≤
          ((τ 1).re*normalFormBound ν)*|t|^3 := by
  classical
  let E := positiveProjection e ν
  let H := operator e ν
  let D := diagonalPart E U
  let K := sylvester e ν U
  let O := crossPart E U
  let C := (1/2:ℝ) • (K*O-O*K)
  let L := sylvester e ν (K*D-D*K)
  obtain ⟨hD,hC,hED,hEC,hDn,hCn,herror⟩ :=
    two_stage_diagonal_approximation e he horth hsum ν hν U hU hUnorm
  obtain ⟨_,hH,_,_,_,_,_,hK,hL,_,_,_,_,_⟩ :=
    two_stage_generators e he horth hsum ν hν U hU hUnorm
  change IsSelfAdjoint H at hH
  change IsSelfAdjoint D at hD
  change IsSelfAdjoint C at hC
  refine ⟨hD,hC,hED,hEC,hDn,hCn,?_⟩
  intro t ht
  have hX : IsSelfAdjoint (H+t • U) := by
    change star (H+t • U)=H+t • U
    simp only [star_add,star_smul,star_trivial,hH.star_eq,hU.star_eq]
  have hB : IsSelfAdjoint (H+t • D+t^2 • C) := by
    change star (H+t • D+t^2 • C)=H+t • D+t^2 • C
    simp only [star_add,star_smul,star_trivial,hH.star_eq,hD.star_eq,hC.star_eq]
  have hX₁ := orbit_selfAdjoint K (H+t • U) hK hX t
  have hl := TracialPositivePart.positive_part_trace_lipschitz M τ htr
    (orbit L (orbit K (H+t • U) t) (t^2)) (H+t • D+t^2 • C)
    (orbit_selfAdjoint L _ hL hX₁ (t^2)) hB
  rw [orbit_positive_part_trace τ htr L _ hL hX₁,
    orbit_positive_part_trace τ htr K _ hK hX] at hl
  have hm : 0≤(τ 1).re := (Complex.nonneg_iff.mp (τ.map_nonneg zero_le_one)).1
  exact hl.trans ((mul_le_mul_of_nonneg_left (herror t ht) hm).trans_eq (by ring))

end SynchronousBinary.FiniteSpectral
