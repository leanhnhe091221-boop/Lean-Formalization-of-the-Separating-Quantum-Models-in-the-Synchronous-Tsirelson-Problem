import SynchronousBinary.Tsirelson.TiltChain

/-! The absolutely convergent diagonal vector in the completed tensor product.
The two cross tests vanish term by term. The central coefficient certifies
that the two sign observables do not cancel on the state. -/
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

abbrev Space := Joint V V
def basis (i : ℤ) : Space := ((ket i ⊗ₜ[ℂ] ket i : V ⊗[ℂ] V) : Space)
def term (i : ℤ) : Space := (weight i : ℂ) • basis i
def raw : Space := ∑' i, term i

lemma norm_basis (i : ℤ) : ‖basis i‖ = 1 := by
  rw [basis,Completion.norm_coe,TensorProduct.norm_tmul,ket_norm,one_mul]

lemma orth (i j : ℤ) : inner ℂ (basis i) (basis j) = if i = j then 1 else 0 := by
  rw [basis,basis,Completion.inner_coe,TensorProduct.inner_tmul,ket_inner]
  split <;> simp

lemma series : HasSum term raw := by
  apply Summable.hasSum
  apply Summable.of_norm
  have he : (fun i : ℤ => ‖term i‖) = weight := by
    funext i
    rw [term,norm_smul,norm_basis,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold weight; positivity)]
  rw [he,summable_int_iff_summable_nat_and_neg]
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  constructor <;> simpa [weight] using h

lemma origin : inner ℂ (basis 0) raw = 1 := by
  have e := (series.mapL (innerSL ℂ (basis 0))).tsum_eq
  change (∑' i, inner ℂ (basis 0) (term i)) = _ at e
  rw [tsum_eq_single (0:ℤ)] at e
  · change inner ℂ (basis 0) (term 0) = inner ℂ (basis 0) raw at e
    rw [← e,term,inner_smul_right,orth,if_pos rfl]
    simp [weight]
  · intro i hi
    rw [term,inner_smul_right,orth,if_neg hi.symm,mul_zero]

lemma raw_pos : 0 < ‖raw‖ := by
  apply norm_pos_iff.mpr
  intro e
  have h := origin
  rw [e,inner_zero_right] at h
  exact zero_ne_one h

def leftZ (b : Bool) := onA V (Z b)
def leftX (b : Bool) := onA V (X b)
def rightZ (b : Bool) := onB V (Z b)
def rightX (b : Bool) := onB V (X b)

lemma left_basis (b : Bool) (i : ℤ) : leftZ b (basis i) = (spin b i : ℂ) • basis i := by
  change completedSpatial (Z b) (1 : Op V) _ = _
  rw [basis,completedSpatial_coe,TensorProduct.mapL_tmul,one_apply_eq_self,Z_ket,
    ← TensorProduct.smul_tmul',Completion.coe_smul]

lemma right_basis (b : Bool) (i : ℤ) : rightZ b (basis i) = (spin b i : ℂ) • basis i := by
  change completedSpatial (1 : Op V) (Z b) _ = _
  rw [basis,completedSpatial_coe,TensorProduct.mapL_tmul,one_apply_eq_self,Z_ket,
    TensorProduct.tmul_smul,Completion.coe_smul]

lemma swap_basis (b : Bool) (i : ℤ) : (leftX b * rightX b) (basis i) = basis (jump b i) := by
  rw [leftX,rightX,onA_mul_onB,basis,completedSpatial_coe,TensorProduct.mapL_tmul,X_ket]
  rfl

lemma same (b : Bool) : leftZ b raw = rightZ b raw := by
  apply (series.mapL (leftZ b)).unique
  refine (series.mapL (rightZ b)).congr_fun ?_
  intro i
  simp only [term,map_smul,left_basis,right_basis]

lemma exchanged (b : Bool) :
    HasSum (fun i => (weight (jump b i) : ℂ) • basis i) ((leftX b * rightX b) raw) := by
  have h := (swap b).hasSum_iff.mpr (series.mapL (leftX b * rightX b))
  change HasSum (fun i => (leftX b * rightX b) (term (jump b i))) _ at h
  simpa only [term,map_smul,swap_basis,jump_twice] using h

theorem perfect (b : Bool) : Perfect (leftZ b) (leftX b) (rightZ b) (rightX b) raw := by
  refine ⟨same b,?_⟩
  have h := ((series.const_smul (5:ℝ)).sub
    ((series.mapL (rightZ b)).const_smul (3:ℝ))).sub ((exchanged b).const_smul (4:ℝ))
  have he (i : ℤ) : (5:ℝ) • term i - (3:ℝ) • rightZ b (term i) -
      (4:ℝ) • ((weight (jump b i) : ℂ) • basis i) = 0 := by
    simp only [term,map_smul,right_basis]
    simp only [Complex.coe_smul,smul_smul,← sub_smul]
    rw [mul_comm (weight i) (spin b i),weight_rec,zero_smul]
  exact h.unique (by simp only [he]; exact hasSum_zero)

lemma disjoint (b : Bool) : ((1-leftZ b)*(1-rightZ (!b))) raw = 0 := by
  have h (i : ℤ) : ((1-leftZ b)*(1-rightZ (!b))) (term i) = 0 := by
    have hs : spin b i = 1 ∨ spin (!b) i = 1 := by
      by_cases hi : i = 0
      · subst i; exact Or.inl (center _)
      rw [other hi b]
      unfold spin
      split <;> simp
    rw [term,map_smul]
    change _ • ((1-leftZ b) ((1-rightZ (!b)) (basis i))) = _
    simp only [sub_apply,one_apply_eq_self,right_basis,map_sub,map_smul,left_basis]
    rcases hs with hh|hh <;> simp [hh]
  apply (series.mapL ((1-leftZ b)*(1-rightZ (!b)))).unique
  simp only [h]
  exact hasSum_zero

lemma excess : (leftZ false + leftZ true) raw = (2:ℂ) • basis 0 := by
  rw [← (series.mapL (leftZ false + leftZ true)).tsum_eq,tsum_eq_single (0:ℤ)]
  · simp [term,weight,left_basis,center,two_smul]
  · intro i hi
    have h : spin true i = -spin false i := other hi false
    rw [term,map_smul,add_apply,left_basis,left_basis,h,Complex.ofReal_neg,neg_smul,
      add_neg_cancel,smul_zero]

theorem success :
    ∃ x : Space, ‖x‖ = 1 ∧ Success leftZ leftX rightZ rightX x := by
  let c : ℝ := ‖raw‖⁻¹
  have hc : 0 < c := inv_pos.mpr raw_pos
  let x := (c:ℂ) • raw
  have hx : ‖x‖ = 1 := by
    rw [show x = _ from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ raw_pos.ne'
  refine ⟨x,hx,fun i => ?_,fun i => ?_,?_⟩
  · exact ⟨by simp only [x,map_smul,(perfect i).1],
      by simp only [x,map_smul,(perfect i).2,smul_zero]⟩
  · rw [eval_eq]
    simp only [x,map_smul,disjoint,smul_zero,inner_zero_right,Complex.zero_re]
  · have ho : inner ℂ raw (basis 0) = 1 := by
      rw [← inner_conj_symm (𝕜 := ℂ),origin,map_one]
    rw [eval_eq]
    simp only [x,map_smul,excess,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ho,mul_one,Complex.re_ofReal_mul]
    norm_num [Complex.mul_re,Complex.mul_im]
    positivity

end Tilt.Chain
end SynchronousBinary.Tsirelson.Binary
