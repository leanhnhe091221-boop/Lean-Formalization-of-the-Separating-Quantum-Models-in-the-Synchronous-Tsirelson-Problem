import SynchronousBinary.Tsirelson.TiltChain

/-! Four local binary projective measurements on each copy of ℓ²(ℤ). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Tilt.Chain
open UniformSpace

def mixed (b : Bool) (s : ℝ) : Op V :=
  (Real.sqrt 41)⁻¹ • ((5:ℝ) • Z b + s • X b)

lemma mixed_sign (b : Bool) (s : ℝ) (hs : s*s = 16) : Sign (mixed b s) := by
  have he : ((5:ℝ) • Z b + s • X b) * ((5:ℝ) • Z b + s • X b) =
      (41:ℝ) • (1 : Op V) := by
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,(Z_sign b).sq,(X_sign b).sq,
      eq_neg_of_add_eq_zero_left (anti b)]
    rw [show (41:ℝ) = 25 + s*s by linarith]
    module
  refine ⟨(IsSelfAdjoint.all _).smul (((IsSelfAdjoint.all _).smul (Z_sign b).sa).add
    ((IsSelfAdjoint.all _).smul (X_sign b).sa)),?_⟩
  have hc : (Real.sqrt 41)⁻¹ * ((Real.sqrt 41)⁻¹ * 41) = 1 := by
    rw [← mul_assoc,← mul_inv,← pow_two,Real.sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num)]
  rw [mixed,smul_mul_assoc,mul_smul_comm,he,smul_smul (Real.sqrt 41)⁻¹ 41,smul_smul,hc,one_smul]

def E : Fin 4 → Op V := ![answer (Z false),answer (X false),answer (Z true),answer (X true)]
def F : Fin 4 → Op V := ![answer (mixed false 4),answer (mixed false (-4)),
  answer (mixed true 4),answer (mixed true (-4))]

lemma projE (i : Fin 4) : IsStarProjection (E i) := by
  fin_cases i
  · exact (Z_sign false).projection
  · exact (X_sign false).projection
  · exact (Z_sign true).projection
  · exact (X_sign true).projection

lemma projF (i : Fin 4) : IsStarProjection (F i) := by
  fin_cases i
  · exact (mixed_sign false 4 (by norm_num)).projection
  · exact (mixed_sign false (-4) (by norm_num)).projection
  · exact (mixed_sign true 4 (by norm_num)).projection
  · exact (mixed_sign true (-4) (by norm_num)).projection

lemma a_eq (i : Bool) : aOp E i = Z i := by
  cases i <;> exact reflect_answer _

lemma u_eq (i : Bool) : uOp E i = X i := by
  cases i <;> exact reflect_answer _

lemma first_eq (i : Bool) : reflect (F (fstQ i)) = mixed i 4 := by
  cases i <;> exact reflect_answer _

lemma second_eq (i : Bool) : reflect (F (sndQ i)) = mixed i (-4) := by
  cases i <;> exact reflect_answer _

lemma z_eq (i : Bool) : zOp F i = Z i := by
  have e : (Real.sqrt 41 / 10) * (Real.sqrt 41)⁻¹ = 1/10 := by
    have h : Real.sqrt 41 ≠ 0 := by positivity
    field_simp
  rw [zOp,first_eq,second_eq,plus,mixed,mixed,← smul_add,smul_smul,e]
  module

lemma w_eq (i : Bool) : wOp F i = X i := by
  have e : (Real.sqrt 41 / 8) * (Real.sqrt 41)⁻¹ = 1/8 := by
    have h : Real.sqrt 41 ≠ 0 := by positivity
    field_simp
  rw [wOp,first_eq,second_eq,minus,mixed,mixed,← smul_sub,smul_smul,e]
  module

lemma reflect_map (φ : Op V →⋆ₐ[ℂ] Op (Joint V V)) (P : Op V) :
    reflect (φ P) = φ (reflect P) := by simp [reflect]

lemma a_local : aOp (fun i => onA V (E i)) = (fun i => onA V (Z i)) := by
  funext i
  rw [aOp,reflect_map,← a_eq]

lemma u_local : uOp (fun i => onA V (E i)) = (fun i => onA V (X i)) := by
  funext i
  rw [uOp,reflect_map,← u_eq]

lemma z_local : zOp (fun i => onB V (F i)) = (fun i => onB V (Z i)) := by
  funext i
  rw [← z_eq i]
  simp only [zOp,reflect_map,plus,← Complex.coe_smul,map_smul,map_add]

lemma w_local : wOp (fun i => onB V (F i)) = (fun i => onB V (X i)) := by
  funext i
  rw [← w_eq i]
  simp only [wOp,reflect_map,minus,← Complex.coe_smul,map_smul,map_sub]

end Tilt.Chain
end SynchronousBinary.Tsirelson.Binary
