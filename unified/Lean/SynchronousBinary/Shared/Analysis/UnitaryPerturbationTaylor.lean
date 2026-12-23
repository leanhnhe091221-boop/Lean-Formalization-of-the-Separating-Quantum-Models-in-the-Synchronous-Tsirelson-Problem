import SynchronousBinary.Shared.Analysis.UnitaryConjugationTaylor
import Mathlib.Tactic.Module

/-! A uniform cubic remainder for conjugating an actual affine perturbation.
The polynomial is explicit; its spectral block cancellation is separate. -/
noncomputable section
namespace SynchronousBinary.UnitaryConjugation
variable {A : Type*} [CStarAlgebra A]

lemma orbit_add (K X Y : A) (t : ℝ) : orbit K (X+Y) t=orbit K X t+orbit K Y t := by
  simp only [orbit,mul_add,add_mul]

lemma orbit_smul (K X : A) (s t : ℝ) : orbit K (s • X) t=s • orbit K X t := by
  simp only [orbit,mul_smul_comm,smul_mul_assoc]

lemma commutator_selfAdjoint (K X : A) (hK : star K= -K) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (K*X-X*K) := by
  change star (K*X-X*K)=K*X-X*K
  simp only [star_sub,star_mul,hK,hX.star_eq,mul_neg,neg_mul,neg_sub_neg]

theorem affine_orbit_remainder (K H U : A) (hK : star K= -K) (t : ℝ) :
    ‖orbit K (H+t • U) t-
      (H+t • (U+(K*H-H*K))+
        t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)))‖≤
      (8*‖K‖^3*‖H‖+4*‖K‖^2*‖U‖)*|t|^3 := by
  let RH := orbit K H t-H-t • (K*H-H*K)-
    (t^2/2) • (K*(K*H-H*K)-(K*H-H*K)*K)
  let RU := orbit K U t-U-t • (K*U-U*K)
  have he : orbit K (H+t • U) t-
      (H+t • (U+(K*H-H*K))+
        t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)))=RH+t • RU := by
    rw [orbit_add,orbit_smul]
    dsimp [RH,RU]
    module
  rw [he]
  calc
    _≤‖RH‖+‖t • RU‖ := norm_add_le _ _
    _=‖RH‖+|t| * ‖RU‖ := by rw [norm_smul,Real.norm_eq_abs]
    _≤(8*‖K‖^3*‖H‖)*|t|^3+|t| * ((4*‖K‖^2*‖U‖)*|t|^2) :=
      add_le_add (orbit_second_order K H hK t)
        (mul_le_mul_of_nonneg_left (orbit_first_order K U hK t) (abs_nonneg t))
    _=_ := by ring

end SynchronousBinary.UnitaryConjugation
