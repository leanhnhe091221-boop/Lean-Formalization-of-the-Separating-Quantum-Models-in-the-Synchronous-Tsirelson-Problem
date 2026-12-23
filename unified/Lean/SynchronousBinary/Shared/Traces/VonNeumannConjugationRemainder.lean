import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace
import SynchronousBinary.Shared.Traces.TracialUnitaryInvariance
import SynchronousBinary.Shared.Analysis.UnitaryPerturbationTaylor

/-! A uniform cubic positive-part trace error after actual exponential
conjugation of H+tU. The subsequent spectral block cancellation and evaluation
of the polynomial's positive part are still separate obligations. -/
noncomputable section
namespace SynchronousBinary.TracialPositivePart
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder UnitaryConjugation NormedSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem affine_positive_part_remainder (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (K H U : M.toStarSubalgebra) (hK : star K= -K)
    (hH : IsSelfAdjoint H) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) (t : ℝ) :
    |(τ (H+t • U)⁺).re-
      (τ (H+t • (U+(K*H-H*K))+
        t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)))⁺).re|≤
      ((τ 1).re*(8*‖K‖^3*‖H‖+4*‖K‖^2))*|t|^3 := by
  let X := H+t • U
  let B := H+t • (U+(K*H-H*K))+
    t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K))
  have hX : IsSelfAdjoint X := by
    change star (H+t • U)=H+t • U
    simp only [star_add,star_smul,star_trivial,hH.star_eq,hU.star_eq]
  have hB : IsSelfAdjoint B := by
    have hC₁ := (commutator_selfAdjoint K H hK hH).star_eq
    have hC₂ := (commutator_selfAdjoint K (K*H-H*K) hK
      (commutator_selfAdjoint K H hK hH)).star_eq
    have hD := (commutator_selfAdjoint K U hK hU).star_eq
    change star B=B
    simp only [B,star_add,star_smul,star_trivial,hH.star_eq,hU.star_eq,hC₁,hC₂,hD]
  let u : unitary M.toStarSubalgebra := ⟨exp (t • K),exp_unitary K hK t⟩
  have hstar : star (exp (t • K))=exp (t • (-K)) := by
    rw [star_exp,star_smul,star_trivial,hK,smul_neg]
  have ho : orbit K X t=(u:M.toStarSubalgebra)*X*star (u:M.toStarSubalgebra) := by
    change exp (t • K)*X*exp (t • (-K))=exp (t • K)*X*star (exp (t • K))
    rw [hstar]
  have hsa : IsSelfAdjoint (orbit K X t) := ho.symm ▸ hX.conjugate (u:M.toStarSubalgebra)
  have ht : τ (orbit K X t)⁺=τ X⁺ := by
    rw [ho,positive_part_trace_conjugate τ htr u X hX]
  have hl := positive_part_trace_lipschitz M τ htr (orbit K X t) B hsa hB
  rw [ht] at hl
  have hm : 0≤(τ 1).re := (Complex.nonneg_iff.mp (τ.map_nonneg zero_le_one)).1
  have he : ‖orbit K X t-B‖≤(8*‖K‖^3*‖H‖+4*‖K‖^2)*|t|^3 := by
    apply (affine_orbit_remainder K H U hK t).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply add_le_add le_rfl
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hUnorm
      (show 0≤4*‖K‖^2 by positivity)
  exact hl.trans ((mul_le_mul_of_nonneg_left he hm).trans_eq (by ring))

end SynchronousBinary.TracialPositivePart
