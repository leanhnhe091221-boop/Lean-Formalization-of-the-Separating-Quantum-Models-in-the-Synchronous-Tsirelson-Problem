import SynchronousBinary.Shared.Analysis.UnitaryPerturbationTaylor

/-! Quantitative control of the second exponential conjugation, at time t^2. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.UnitaryConjugation
variable {A : Type*} [CStarAlgebra A]

lemma orbit_sub (K X Y : A) (t : ℝ) : orbit K (X-Y) t=orbit K X t-orbit K Y t := by
  simp only [orbit,mul_sub,sub_mul]

lemma orbit_zero_order (K X : A) (hK : star K= -K) (t : ℝ) :
    ‖orbit K X t-X‖≤(2*‖K‖*‖X‖)*|t| := by
  have h := UniformTaylor.norm_sub_le (orbit K X) (orbit K (K*X-X*K)) t
    (2*‖K‖*‖X‖) (orbit_derivative K X)
    (fun s _ => by rw [orbit_norm K _ hK]; exact commutator_norm_le K X)
  simpa only [orbit_zero] using h

theorem quadratic_orbit_remainder (L H D Q : A) (hL : star L= -L) (t : ℝ) (ht : |t|≤1) :
    ‖orbit L (H+t • D+t^2 • Q) (t^2)-
      (H+t • D+t^2 • (Q+(L*H-H*L)))‖≤
      (4*‖L‖^2*‖H‖+2*‖L‖*‖D‖+2*‖L‖*‖Q‖)*|t|^3 := by
  let RH := orbit L H (t^2)-H-t^2 • (L*H-H*L)
  let RD := orbit L D (t^2)-D
  let RQ := orbit L Q (t^2)-Q
  have he : orbit L (H+t • D+t^2 • Q) (t^2)-
      (H+t • D+t^2 • (Q+(L*H-H*L)))=RH+t • RD+t^2 • RQ := by
    simp only [orbit_add,orbit_smul]
    dsimp [RH,RD,RQ]
    module
  have hpow : |t|^4≤|t|^3 := by
    simpa only [←pow_succ,mul_one] using
      mul_le_mul_of_nonneg_left ht (pow_nonneg (abs_nonneg t) 3)
  have hH : ‖RH‖≤(4*‖L‖^2*‖H‖)*|t|^4 := by
    have h := orbit_first_order L H hL (t^2)
    rw [abs_pow,←pow_mul] at h
    exact h
  have hD : ‖RD‖≤(2*‖L‖*‖D‖)*|t|^2 := by
    have h := orbit_zero_order L D hL (t^2)
    rw [abs_pow] at h
    exact h
  have hQ : ‖RQ‖≤(2*‖L‖*‖Q‖)*|t|^2 := by
    have h := orbit_zero_order L Q hL (t^2)
    rw [abs_pow] at h
    exact h
  rw [he]
  calc
    _≤‖RH‖+‖t • RD‖+‖t^2 • RQ‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _=‖RH‖+|t| * ‖RD‖+|t|^2*‖RQ‖ := by simp only [norm_smul,Real.norm_eq_abs,abs_pow]
    _≤(4*‖L‖^2*‖H‖)*|t|^4+|t| * ((2*‖L‖*‖D‖)*|t|^2)+
        |t|^2*((2*‖L‖*‖Q‖)*|t|^2) := by gcongr
    _=(4*‖L‖^2*‖H‖)*|t|^4+(2*‖L‖*‖D‖)*|t|^3+
        (2*‖L‖*‖Q‖)*|t|^4 := by ring
    _≤(4*‖L‖^2*‖H‖)*|t|^3+(2*‖L‖*‖D‖)*|t|^3+
        (2*‖L‖*‖Q‖)*|t|^3 := by gcongr
    _=_ := by ring

theorem two_stage_remainder (K L H U D Q C : A)
    (hK : star K= -K) (hL : star L= -L)
    (hD : U+(K*H-H*K)=D)
    (hQ : (K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)=Q)
    (hC : Q+(L*H-H*L)=C) (t : ℝ) (ht : |t|≤1) :
    ‖orbit L (orbit K (H+t • U) t) (t^2)-(H+t • D+t^2 • C)‖≤
      (8*‖K‖^3*‖H‖+4*‖K‖^2*‖U‖+
        (4*‖L‖^2*‖H‖+2*‖L‖*‖D‖+2*‖L‖*‖Q‖))*|t|^3 := by
  let B := H+t • D+t^2 • Q
  have hfirst : ‖orbit K (H+t • U) t-B‖≤(8*‖K‖^3*‖H‖+4*‖K‖^2*‖U‖)*|t|^3 := by
    simpa only [hD,hQ] using affine_orbit_remainder K H U hK t
  have hsecond : ‖orbit L B (t^2)-(H+t • D+t^2 • C)‖≤
      (4*‖L‖^2*‖H‖+2*‖L‖*‖D‖+2*‖L‖*‖Q‖)*|t|^3 := by
    simpa only [hC] using quadratic_orbit_remainder L H D Q hL t ht
  have hdist : ‖orbit L (orbit K (H+t • U) t) (t^2)-orbit L B (t^2)‖=
      ‖orbit K (H+t • U) t-B‖ := by rw [←orbit_sub,orbit_norm L _ hL]
  calc
    _≤‖orbit L (orbit K (H+t • U) t) (t^2)-orbit L B (t^2)‖+
        ‖orbit L B (t^2)-(H+t • D+t^2 • C)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤(8*‖K‖^3*‖H‖+4*‖K‖^2*‖U‖)*|t|^3+
        (4*‖L‖^2*‖H‖+2*‖L‖*‖D‖+2*‖L‖*‖Q‖)*|t|^3 := by rw [hdist]; exact add_le_add hfirst hsecond
    _=_ := by ring

end SynchronousBinary.UnitaryConjugation
