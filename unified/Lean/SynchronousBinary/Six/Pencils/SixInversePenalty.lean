import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart
import SynchronousBinary.Six.Analysis.SixPOVMColumn
import SynchronousBinary.Shared.Traces.TracialProjectionPairing

/-! The Woodbury penalty in the second-order term of the six-question pencil.
All inverses are in a unital algebra (in the application, the horizontal corner).
Using `1+rPGP` rather than a corner inverse also covers `P = 0`. -/
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem woodbury_projection (D : Aˣ) (P : A) (hp : P*P = P) (r : ℝ)
    (G K : A) (hG : (D:A)*G = 1) (hK : (1+r • (P*G*P))*K = 1)
    (hZ : IsUnit ((D:A)+r • P)) :
    G - (((D:A)+r • P)⁻¹ʳ) = r • (G*P*K*P*G) := by
  let Z := (D:A)+r • P
  let L := 1+r • (P*G*P)
  have h₁ : Z*G = 1+r • (P*G) := by rw [add_mul, smul_mul_assoc, hG]
  have h₂ : Z*(G*P) = P*L := by
    rw [← mul_assoc, h₁, add_mul, one_mul, smul_mul_assoc]
    change _ = P*(1+r • (P*G*P))
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc P (P*G) P, ← mul_assoc P P G, hp]
  have h₃ : Z*(G*P*K*P*G) = P*G := by
    rw [← mul_assoc Z _ G, ← mul_assoc Z _ P, ← mul_assoc Z _ K, h₂, mul_assoc P L K,
      hK, mul_one, hp]
  have h₄ : Z*(G-r • (G*P*K*P*G)) = 1 := by rw [mul_sub, h₁, mul_smul_comm, h₃, add_sub_cancel_right]
  have h₅ := congrArg (Z⁻¹ʳ * ·) h₄
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hZ, one_mul, mul_one] at h₅
  change G - Z⁻¹ʳ = _
  rw [← h₅, sub_sub_cancel]

/-- Quantitative penalty, uniform whenever the inverse level is bounded by `m`.
In the manuscript `D` here is `γ D` and one can take `m=1/d`. -/
theorem inverse_penalty (ρ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, ρ (a*b) = ρ (b*a))
    (hf : ∀ a, ρ (star a*a) = 0 → a = 0) (D : Aˣ) (hD : 0 ≤ (D:A))
    (P : A) (hP : IsStarProjection P) (r m : ℝ) (hr : 0 < r) (hm : 0 ≤ m)
    (bound : (↑D⁻¹ : A) ≤ m • (1:A)) :
    let G := (↑D⁻¹ : A)
    let B := 1-P
    let T := P*G*B
    let penalty := (ρ (B*(G-((D:A)+r • P)⁻¹ʳ))).re
    r/(1+r*m) * (ρ (star T*T)).re ≤ penalty ∧ (penalty = 0 ↔ Commute P (D:A)) := by
  let G := (↑D⁻¹ : A)
  let B := 1-P
  let T := P*G*B
  let Z := (D:A)+r • P
  let L := 1+r • (P*G*P)
  let k := 1+r*m
  have hG : 0 ≤ G := CFC.inv_nonneg_of_nonneg D hD
  have hB := hP.one_sub
  have hPGP : 0 ≤ P*G*P := by simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hG P
  have hPGPb : P*G*P ≤ m • (1:A) := calc
    _ ≤ P*(m • (1:A))*P := by simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_le_conjugate bound P
    _ = m • P := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hP.isIdempotentElem.eq]
    _ ≤ _ := smul_le_smul_of_nonneg_left hP.le_one hm
  have hLu : IsUnit L := CStarAlgebra.isUnit_of_le (1:A) (le_add_of_nonneg_right (smul_nonneg hr.le hPGP)) (isUnit_one.isStrictlyPositive zero_le_one)
  let K := (↑hLu.unit⁻¹ : A)
  have hLK : L*K = 1 := by simpa only [IsUnit.unit_spec] using hLu.unit.mul_inv
  have hZ : IsUnit Z := CStarAlgebra.isUnit_of_le (D:A) (le_add_of_nonneg_right (smul_nonneg hr.le hP.nonneg))
    ((Units.isStrictlyPositive_iff).mpr hD)
  have hW := woodbury_projection D P hP.isIdempotentElem.eq r G K D.mul_inv hLK hZ
  have hk : 0 < k := by dsimp [k]; positivity
  let kU := Units.map (algebraMap ℝ A).toMonoidHom (Units.mk0 k hk.ne')
  have hLk : (hLu.unit : A) ≤ (kU : A) := by
    rw [hLu.unit_spec]
    change L ≤ algebraMap ℝ A k
    rw [Algebra.algebraMap_eq_smul_one]
    calc L ≤ 1 + r • (m • (1:A)) := add_le_add (le_refl (1:A)) (smul_le_smul_of_nonneg_left hPGPb hr.le)
         _ = _ := by dsimp [k]; module
  have hKi : k⁻¹ • (1:A) ≤ K := by
    have hLpos : 0 ≤ (hLu.unit:A) := by rw [hLu.unit_spec]; exact add_nonneg zero_le_one (smul_nonneg hr.le hPGP)
    have HI := CStarAlgebra.inv_le_inv hLpos hLk
    change algebraMap ℝ A k⁻¹ ≤ K at HI
    simpa only [Algebra.algebraMap_eq_smul_one] using HI
  let τ := realPartTrace ρ.toLinearMap
  have sb : star B = B := hB.isSelfAdjoint.star_eq
  have cp : τ (B*(G-Z⁻¹ʳ)) = r * τ (star T*K*T) := by
    rw [show G-Z⁻¹ʳ = _ from hW]
    change (ρ (B*(r • (G*P*K*P*G)))).re = _
    rw [TracialPositivePart.projection_pairing_eq_compression ρ htr B _ hB]
    change τ (B*(r • (G*P*K*P*G))*B) = _
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, T, star_mul,
      hP.isSelfAdjoint.star_eq, sb, hG.isSelfAdjoint.star_eq, mul_assoc]
  have lb := star_left_conjugate_le_conjugate hKi T
  have ml : k⁻¹ • (star T*T) ≤ star T*K*T := by simpa only [mul_smul_comm, mul_one, smul_mul_assoc] using lb
  have tbound : k⁻¹ * τ (star T*T) ≤ τ (star T*K*T) := by
    have le := (Complex.le_def.mp (ρ.monotone ml)).1
    change τ (k⁻¹ • (star T*T)) ≤ τ (star T*K*T) at le
    simpa only [map_smul, smul_eq_mul] using le
  change r/k * τ (star T*T) ≤ τ (B*(G-Z⁻¹ʳ)) ∧ (τ (B*(G-Z⁻¹ʳ)) = 0 ↔ Commute P (D:A))
  rw [cp, div_eq_mul_inv, mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left tbound hr.le, ?_, ?_⟩
  · intro hz
    have hpos : 0 ≤ τ (star T*T) := (Complex.nonneg_iff.mp (ρ.map_nonneg (star_mul_self_nonneg T))).1
    have hz' := (mul_eq_zero.mp hz).resolve_left hr.ne'
    have hv : τ (star T*T) = 0 := by
      rw [hz'] at tbound
      apply le_antisymm _ hpos
      by_contra! hp
      exact (not_lt_of_ge tbound) (mul_pos (inv_pos.mpr hk) hp)
    have ht := ProjectionDifference.faithful_of_real_square_zero ρ hf T hv
    have he : P*G = P*G*P := by
      change P*G*(1-P) = 0 at ht
      rwa [mul_sub, mul_one, sub_eq_zero] at ht
    have he' := congrArg star he
    simp only [star_mul, hP.isSelfAdjoint.star_eq, hG.isSelfAdjoint.star_eq, ← mul_assoc] at he'
    have hcomm : Commute P (↑D⁻¹ : A) := he.trans he'.symm
    simpa using hcomm.units_inv_right
  · intro comm
    have hPG : P*G = G*P := comm.units_inv_right.eq
    have ht : T = 0 := by
      rw [show T = P*G*(1-P) from rfl, hPG, mul_assoc, hP.mul_one_sub_self, mul_zero]
    simp [ht]

end SynchronousBinary.Six
