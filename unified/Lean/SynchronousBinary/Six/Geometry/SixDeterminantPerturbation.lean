import SynchronousBinary.Six.Analysis.SixFreeBlocks

/-! A model-independent perturbation estimate for the folded determinant.
It requires a lower bound only at the first matrix. The other endpoint can
therefore be a limiting Green kernel in a varying coefficient algebra. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set Filter
open scoped CStarAlgebra Ring ComplexOrder
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

lemma accretive_inv_norm (x : A) {r : ℝ} (r0 : 0<r) (acc : (2*r) • (1:A)≤star x+x) : ‖x⁻¹ʳ‖≤r⁻¹ := by
  have ux := accretive_unit x r0 acc; let H := star x*x
  have sa : IsSelfAdjoint H := (star_mul_self_nonneg x).isSelfAdjoint
  have lower : (algebraMap ℝ A) (r^2)≤H := by rw [Algebra.algebraMap_eq_smul_one]; exact square_bound x r r0 acc
  have lo (t) (ht : t∈spectrum ℝ H) : r^2≤t := (algebraMap_le_iff_le_spectrum sa).mp lower t ht
  have e : H⁻¹ʳ=cfc (fun t : ℝ=>t⁻¹) H := by simpa only [id_eq,cfc_id _ _ sa] using (cfc_inv id H (fun t ht=>((sq_pos_of_pos r0).trans_le (lo t ht)).ne') continuous_id.continuousOn sa).symm
  have n : ‖H⁻¹ʳ‖≤(r⁻¹)^2 := by rw [e]; apply norm_cfc_le (sq_nonneg _); intro t ht; rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ((sq_pos_of_pos r0).trans_le (lo t ht))),inv_pow]; exact inv_anti₀ (sq_pos_of_pos r0) (lo t ht)
  rw [show H⁻¹ʳ=x⁻¹ʳ*star x⁻¹ʳ by rw [show H=star x*x from rfl,inverse_product ux.star ux,inverse_star ux],CStarRing.norm_self_mul_star] at n
  nlinarith only [n,norm_nonneg x⁻¹ʳ,inv_pos.mpr r0]

private lemma small_cumulant (τ : A →L[ℝ] ℝ) {C : ℝ} (c0 : 0≤C) (nt : ∀ x,|τ x|≤C*‖x‖) (v : A) (small : ‖v‖≤1/2) : |cumulant τ v|≤2*C*‖v‖ := by
  let r := ‖v‖; have r0 : 0≤r := norm_nonneg _; have r1 : r<1 := small.trans_lt (by norm_num)
  let f := fun n : ℕ=>τ (v^(n+1))/((n:ℝ)+1); have bd (n : ℕ) : ‖f n‖≤(C*r)*r^n := by
    rw [Real.norm_eq_abs]; dsimp only [f]; rw [abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
    calc _ ≤ |τ (v^(n+1))| := div_le_self (abs_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
         _ ≤ C*r^(n+1) := (nt _).trans (mul_le_mul_of_nonneg_left (norm_pow_le ..) c0)
         _ = _ := by rw [pow_succ]; ring
  have geo := (hasSum_geometric_of_lt_one r0 r1).mul_left (C*r); have sm := geo.summable.of_nonneg_of_le (fun _=>norm_nonneg _) bd
  change ‖∑' n,f n‖≤_; refine (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum bd geo.summable).trans ?_)
  rw [geo.tsum_eq]; have gap : (1-r)⁻¹≤2 := (inv_le_comm₀ (sub_pos.mpr r1) (by norm_num)).mpr (by change (2:ℝ)⁻¹≤1-r; norm_num; linarith only [small])
  exact (mul_le_mul_of_nonneg_left gap (mul_nonneg c0 r0)).trans_eq (by dsimp only [r]; ring)

/-- The constant involves the trace bound `C` of the folded algebra and its
spectral floor `r`; it does not involve the original number of path sites. -/
theorem determinant_perturbation (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a)
    {C r : ℝ} (c0 : 0≤C) (nt : ∀ x,|τ x|≤C*‖x‖) (r0 : 0<r) (X Y : A) (acc : (2*r) • (1:A)≤star X+X) (small : r⁻¹*‖Y-X‖≤1/2) :
    |determinant τ Y-determinant τ X|≤2*C*r⁻¹*‖Y-X‖ := by
  let v := -(X⁻¹ʳ*(Y-X)); have u := accretive_unit X r0 acc; have cap : ‖v‖≤r⁻¹*‖Y-X‖ := by rw [show ‖v‖=‖X⁻¹ʳ*(Y-X)‖ from norm_neg _]; exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (accretive_inv_norm X r0 acc) (norm_nonneg _))
  have lo : ‖v‖<1 := (cap.trans small).trans_lt (by norm_num)
  have e : X*(1-v)=Y := by dsimp [v]; rw [sub_neg_eq_add,mul_add,mul_one,←mul_assoc,Ring.mul_inverse_cancel _ u,one_mul]; abel
  have eq := determinant_mul τ cyc u (Units.oneSub v lo).isUnit; change determinant τ (X*(1-v))=_ at eq
  rw [e] at eq; change determinant τ Y=determinant τ X+determinant τ (1-v) at eq; rw [determinant_series τ cyc herm v lo] at eq
  calc _ = |cumulant τ v| := by rw [eq,add_sub_cancel_left,abs_neg]
       _ ≤ 2*C*‖v‖ := small_cumulant τ c0 nt v (cap.trans small)
       _ ≤ _ := by rw [mul_assoc (2*C)]; exact mul_le_mul_of_nonneg_left cap (by positivity)

end SynchronousBinary.Six.Path.LogTrace
