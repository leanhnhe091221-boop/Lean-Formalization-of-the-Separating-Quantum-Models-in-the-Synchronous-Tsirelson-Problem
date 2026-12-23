import SynchronousBinary.Six.Clocks.SixFiniteGreen

/-! A quantitative determinant bound for accretive contractions. The proof
uses the two Hilbert-space-square identities for `X-r`, rather than normality
of `X`. Thus it applies to arbitrary compressed resolvents. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real
open scoped Real CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

omit [Nontrivial A] in
lemma square_bound (x : A) (r : ℝ) (r0 : 0<r) (acc : (2*r) • (1:A)≤star x+x) :
    r^2 • (1:A)≤star x*x := by
  have psq := star_mul_self_nonneg (x-r • (1:A))
  have ex : star (x-r • (1:A))*(x-r • 1)=star x*x-r • (star x+x)+r^2 • 1 := by
    simp only [star_sub,star_smul,star_trivial,star_one,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_smul,smul_sub,smul_add,sq]; abel
  rw [ex] at psq; have e := smul_le_smul_of_nonneg_left acc r0.le
  have s : (r^2 • (1:A))+(r^2 • 1)=r • ((2*r) • (1:A)) := by rw [←add_smul,smul_smul]; congr 1; ring
  rw [←s] at e; have h : r • (star x+x)≤star x*x+r^2 • (1:A) := by rw [←sub_nonneg]; convert psq using 1; abel
  exact le_of_add_le_add_right (e.trans h)

omit [Nontrivial A] in
lemma accretive_spectrum (x : A) {r : ℝ} (r0 : 0<r) (acc : (2*r) • (1:A)≤star x+x) (ctr : ‖x‖≤1) :
    ∀ t∈spectrum ℝ (star x*x), r^2≤t ∧ t≤1 := by
  have sa := (star_mul_self_nonneg x).isSelfAdjoint
  have low := square_bound x r r0 acc
  have up : star x*x≤(algebraMap ℝ A) 1 := by
    rw [map_one]; apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x)).mp
    rw [CStarRing.norm_star_mul_self]; exact (mul_le_of_le_one_right (norm_nonneg _) ctr).trans ctr
  intro t ht; exact ⟨(algebraMap_le_iff_le_spectrum sa).mp (by rw [Algebra.algebraMap_eq_smul_one]; exact low) _ ht,(le_algebraMap_iff_spectrum_le sa).mp up _ ht⟩

omit [Nontrivial A] in
lemma accretive_unit (x : A) {r : ℝ} (r0 : 0<r) (acc : (2*r) • (1:A)≤star x+x) : IsUnit x := by
  have unit (a : A) (ac : (2*r) • (1:A)≤star a+a) : IsUnit (star a*a) := by
    have h : IsStrictlyPositive ((r^2) • (1:A)) := by
      rw [←Algebra.algebraMap_eq_smul_one]; exact ((IsUnit.mk0 _ (pow_ne_zero 2 r0.ne')).map (algebraMap ℝ A)).isStrictlyPositive (by rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg (sq_nonneg _) zero_le_one)
    exact CStarAlgebra.isUnit_of_le _ (square_bound a r r0 ac) h
  have l := unit x acc; have h := unit (star x) (by simpa only [star_star,add_comm x (star x)] using acc)
  rw [star_star] at h
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨star x*(x*star x)⁻¹ʳ,by rw [←mul_assoc,Ring.mul_inverse_cancel _ h]⟩,⟨(star x*x)⁻¹ʳ*star x,by rw [mul_assoc,Ring.inverse_mul_cancel _ l]⟩⟩

omit [Nontrivial A] in
/-- An unnormalized positive functional is allowed. When this is used on
the two deleted copies of the root, `τ 1=2`, independently of wall length. -/
theorem accretive_determinant (τ : A →L[ℝ] ℝ) (mono : Monotone τ) (x : A) {r : ℝ} (r0 : 0<r) (acc : (2*r) • (1:A)≤star x+x) (ctr : ‖x‖≤1) :
    Real.log r*τ 1≤determinant τ x ∧ determinant τ x≤0 := by
  let H := star x*x; have sa : IsSelfAdjoint H := (star_mul_self_nonneg x).isSelfAdjoint
  have spec := accretive_spectrum x r0 acc ctr
  have ct : ContinuousOn Real.log (spectrum ℝ H) := Real.continuousOn_log.mono (fun t ht=>((sq_pos_of_pos r0).trans_le (spec _ ht).1).ne')
  have lo := algebraMap_le_cfc Real.log (Real.log (r^2)) H (fun t ht=> Real.log_le_log (sq_pos_of_pos r0) (spec t ht).1) ct sa
  have hi := cfc_le_algebraMap Real.log 0 H (fun t ht=>Real.log_nonpos ((sq_nonneg r).trans (spec t ht).1) (spec t ht).2) ct sa
  rw [Real.log_pow,Algebra.algebraMap_eq_smul_one] at lo; rw [map_zero] at hi
  have l := mono lo; have h := mono hi; rw [map_smul,smul_eq_mul] at l; rw [map_zero] at h; norm_num only [Nat.cast_ofNat] at l
  change _≤τ (cfc Real.log H)/2 ∧ _; change _ ∧ τ (cfc Real.log H)/2≤0; constructor <;> linarith only [l,h]

end SynchronousBinary.Six.Path.LogTrace
