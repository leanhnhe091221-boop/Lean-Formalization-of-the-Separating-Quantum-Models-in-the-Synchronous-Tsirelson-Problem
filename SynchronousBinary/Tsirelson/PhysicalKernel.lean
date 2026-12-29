import SynchronousBinary.Tsirelson.Physical

/-! §7.1, exactness of the physical tangent complex. We count the
dimensions by tracing the idempotents in the complexification. The
calculation also gives the inverse to the orbit map on its range. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def entry (i j : ι) : Mat ι →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma op_trace (F : Mat ι →ₗ[ℂ] Mat ι) :
    LinearMap.trace ℂ _ F = ∑ i, ∑ j, F (single i j 1) i j := by
  have he : F = ∑ i, ∑ j, (entry i j).smulRight (F (single i j 1)) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,← map_smul,← map_sum]
    congr 1
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change single i j (X i j) = X i j • single i j 1
    ext k l
    simp [single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,LinearMap.trace_smulRight]
  rfl

def sandwich (s : Mat ι) : Mat ι →ₗ[ℂ] Mat ι where
  toFun X := s * X * s
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' z X := by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

lemma trace_sandwich (s : Mat ι) : LinearMap.trace ℂ _ (sandwich s) = s.trace ^ 2 := by
  rw [op_trace,pow_two,trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (s * single i j (1:ℂ) * s : Mat ι) i j = s i i * s j j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [mul_single_apply_same,mul_one]
  · exact fun k _ hk => by rw [mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]

def tangent (s : Mat ι) : Mat ι →ₗ[ℂ] Mat ι :=
  (1/2 : ℂ) • (LinearMap.id - sandwich s)

lemma tangent_apply (s X : Mat ι) : tangent s X = (1/2 : ℂ) • (X-s*X*s) := rfl

lemma tangent_mem {s : Mat ι} (hs : s*s = 1) (X : Mat ι) :
    s * tangent s X + tangent s X * s = 0 := by
  rw [tangent_apply,smul_mul_assoc,mul_smul_comm,← smul_add]
  apply smul_eq_zero.mpr
  right
  rw [mul_sub,sub_mul,← mul_assoc s (s*X) s,← mul_assoc s s X,mul_assoc (s*X) s s,
    hs,one_mul,mul_one]
  abel

lemma tangent_id {s : Mat ι} (hs : s*s = 1) {X : Mat ι}
    (h : s * X + X * s = 0) : tangent s X = X := by
  rw [tangent_apply,eq_neg_of_add_eq_zero_left h,neg_mul,mul_assoc,hs,mul_one]
  module

lemma trace_tangent {s : Mat ι} (ht : s.trace ^ 2 = 1) :
    LinearMap.trace ℂ _ (tangent s) =
      (1/2 : ℂ) * (LinearMap.trace ℂ (Mat ι) LinearMap.id - 1) := by
  rw [tangent,map_smul,map_sub,trace_sandwich,ht,smul_eq_mul]

variable [Nonempty ι]

lemma trace_E : LinearMap.trace ℂ (Mat ι) E = 1 := by
  have he : (E : Mat ι →ₗ[ℂ] Mat ι) =
      (↑(Fintype.card ι) : ℂ)⁻¹ • (traceLinearMap ι ℂ ℂ).smulRight 1 := by
    refine LinearMap.ext fun X => ?_
    rw [E_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,traceLinearMap_apply,
      smul_smul,div_eq_inv_mul]
  rw [he,map_smul,LinearMap.trace_smulRight,traceLinearMap_apply,trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

namespace Block
variable (p : Block ι)

def H : Quad ι →ₗ[ℂ] Quad ι :=
  ∑ i : Fin 4, (LinearMap.single ℂ (fun _ => Mat ι) i).comp
    ((tangent (p.s i)).comp (LinearMap.proj i))

omit [Nonempty ι] in
lemma H_apply (V : Quad ι) (i : Fin 4) : p.H V i = tangent (p.s i) (V i) := by
  simp [H,LinearMap.sum_apply,Finset.sum_apply,Pi.single_apply]

lemma trace_H : LinearMap.trace ℂ _ p.H =
    2 * LinearMap.trace ℂ (Mat ι) (LinearMap.id - E) := by
  have he (i : Fin 4) : ((tangent (p.s i)).comp (LinearMap.proj i)).comp
      (LinearMap.single ℂ (fun _ : Fin 4 => Mat ι) i) = tangent (p.s i) := by
    refine LinearMap.ext fun X => ?_
    simp
  rw [H,map_sum,map_sub,trace_E]
  have ha (i : Fin 4) : LinearMap.trace ℂ _ ((LinearMap.single ℂ (fun _ : Fin 4 => Mat ι) i).comp
      ((tangent (p.s i)).comp (LinearMap.proj i))) =
      (1/2 : ℂ) * (LinearMap.trace ℂ (Mat ι) LinearMap.id - 1) := by
    rw [LinearMap.trace_comp_comm',he,trace_tangent (p.tr i)]
  simp_rw [ha]
  simp [Finset.sum_const]
  ring

def W : Quad ι →ₗ[ℂ] Mat ι := ∑ i : Fin 4, p.w i • LinearMap.proj i

def L : Mat ι →ₗ[ℂ] Quad ι := LinearMap.pi fun i => (D (p.s i)).comp (p.T i)

def O : Mat ι →ₗ[ℂ] Quad ι := LinearMap.pi fun i => D (p.s i)

/-- Left inverse for the orbit map on centered generators. -/
def K : Quad ι →ₗ[ℂ] Mat ι := -∑ i : Fin 4, p.w i • (p.U i).comp (LinearMap.proj i)

omit [Nonempty ι] in
lemma W_apply (V : Quad ι) : p.W V = ∑ i, p.w i • V i := by
  simp only [W,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]

lemma L_apply (X : Mat ι) (i : Fin 4) : p.L X i = D (p.s i) (p.T i X) := rfl

omit [Nonempty ι] in
lemma O_apply (X : Mat ι) (i : Fin 4) : p.O X i = D (p.s i) X := rfl

lemma K_apply (V : Quad ι) : p.K V = -∑ i, p.w i • p.U i (V i) := by
  simp only [K,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]

lemma W_L (X : Mat ι) : p.W (p.L X) = X - E X := by rw [W_apply]; exact p.lift X

lemma K_O (X : Mat ι) : p.K (p.O X) = X - E X := by
  simp_rw [K_apply,O_apply,p.dual,neg_sub]

omit [Nonempty ι] in
lemma W_O (X : Mat ι) : p.W (p.O X) = 0 := by
  simp only [W_apply,O_apply,D_apply,smul_sub,Finset.sum_sub_distrib]
  have he : X * (∑ i, p.w i • p.s i) - (∑ i, p.w i • p.s i) * X = 0 := by
    rw [p.balance,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
  simpa only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc] using he

lemma E_K (V : Quad ι) : E (p.K V) = 0 := by
  simp [K_apply,LinearMap.map_smul_of_tower]

/-- Projection onto the kernel within the tangent space. -/
def J : Quad ι →ₗ[ℂ] Quad ι := p.H - p.L.comp (p.W.comp p.H)

lemma J_apply (V : Quad ι) : p.J V = p.H V - p.L (p.W (p.H V)) := rfl

lemma J_mem (V : Quad ι) (i : Fin 4) :
    p.s i * p.J V i + p.J V i * p.s i = 0 := by
  rw [J_apply,Pi.sub_apply,H_apply,L_apply,mul_sub,sub_mul,sub_add_sub_comm,
    tangent_mem (p.sq _),add_comm (p.s i * D _ _),D_anticomm (p.sq _),sub_zero]

lemma W_J (V : Quad ι) : p.W (p.J V) = 0 := by
  have h (i : Fin 4) : E (tangent (p.s i) (V i)) = 0 := by
    have he := E_D (p.s i) (D (p.s i) (V i))
    rw [D_sq (p.sq i),map_smul,smul_eq_zero] at he
    rw [tangent_apply,map_smul,he.resolve_left (by norm_num),smul_zero]
  rw [J_apply,map_sub,W_L,sub_sub_cancel]
  simp [W_apply,H_apply,LinearMap.map_smul_of_tower,h]

lemma J_id (V : Quad ι) (ht : ∀ i, p.s i * V i + V i * p.s i = 0)
    (hw : p.W V = 0) : p.J V = V := by
  have he : p.H V = V := funext fun i => (p.H_apply V i).trans (tangent_id (p.sq i) (ht i))
  rw [J_apply,he,hw,map_zero,sub_zero]

lemma J_J (V : Quad ι) : p.J (p.J V) = p.J V := p.J_id _ (p.J_mem V) (p.W_J V)

lemma J_O (X : Mat ι) : p.J (p.O X) = p.O X :=
  p.J_id _ (fun i => by rw [O_apply,add_comm,D_anticomm (p.sq i)]) (p.W_O X)

lemma H_L (X : Mat ι) : p.H (p.L X) = p.L X := by
  funext i
  rw [H_apply,L_apply]
  exact tangent_id (p.sq i) (by rw [add_comm,D_anticomm (p.sq i)])

lemma trace_J : LinearMap.trace ℂ _ p.J =
    LinearMap.trace ℂ (Mat ι) (LinearMap.id - E) := by
  have he : (p.W.comp p.H).comp p.L = LinearMap.id - E := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,H_L,W_L]
    rfl
  rw [J,map_sub,p.trace_H,LinearMap.trace_comp_comm',he,two_mul,add_sub_cancel_right]

/-- The defect of the orbit inside the kernel is idempotent with zero
trace. This avoids separate dimension counts for real and complex spaces. -/
theorem kernel_eq_orbit : p.J = p.O.comp (p.K.comp p.J) := by
  let F := p.J - p.O.comp (p.K.comp p.J)
  have hf (V : Quad ι) : F V = p.J V - p.O (p.K (p.J V)) := rfl
  have hi : IsIdempotentElem F := by
    change F * F = F
    refine LinearMap.ext fun V => ?_
    change F (F V) = F V
    rw [hf,hf,map_sub,J_J,J_O,map_sub,K_O,E_K,sub_zero,sub_self,map_zero,sub_zero]
  have he : (p.K.comp p.J).comp p.O = LinearMap.id - E := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,J_O,K_O]
    rfl
  have ht : LinearMap.trace ℂ _ F = 0 := by
    unfold F
    rw [map_sub,trace_J,
      LinearMap.trace_comp_comm',he,sub_self]
  exact sub_eq_zero.mp (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi |>.mp ht)

/-- An explicit centered common generator for any zero weighted tangent. -/
theorem orbit (V : Quad ι) (ht : ∀ i, p.s i * V i + V i * p.s i = 0)
    (hw : ∑ i, p.w i • V i = 0) (i : Fin 4) : D (p.s i) (p.K V) = V i := by
  have hj := p.J_id V ht (by rw [W_apply,hw])
  have he := LinearMap.congr_fun p.kernel_eq_orbit V
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hj] at he
  exact congrFun he.symm i

lemma star_K (V : Quad ι) (hs : ∀ i, IsSelfAdjoint (V i)) :
    star (p.K V) = -p.K V := by
  have h (i : Fin 4) : star (p.U i (V i)) = -p.U i (V i) := by
    rw [← neg_neg (star _),← p.star_U,(hs i).star_eq]
  simp [K_apply,star_sum,star_smul,h,Finset.sum_neg_distrib]

end Block
end SynchronousBinary.Tsirelson.Physical
