import SynchronousBinary.Six.Pencils.SixCompressedInteraction

/-! Uniform operator bounds for the free resolvent at imaginary height `y`.
In particular, no constant grows with the number of Dirichlet sites. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Complex
open scoped Real CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma inverse_star {a : A} (ua : IsUnit a) : (star a)⁻¹ʳ=star a⁻¹ʳ := by
  apply ua.star.mul_right_inj.mp; rw [Ring.mul_inverse_cancel _ ua.star,←star_mul,Ring.inverse_mul_cancel _ ua,star_one]

def lorentzian (h : A) (y : ℝ) := cfc (fun s : ℝ=>(y^2+s^2)⁻¹) h
omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma resolvent_gram (h : A) (sa : IsSelfAdjoint h) {y : ℝ} (hy : 0<y) :
    (shift h y)⁻¹ʳ * star (shift h y)⁻¹ʳ=lorentzian h y := by
  let X := shift h y; have u : IsUnit X := shift_unit sa hy
  have eq : cfc (fun t : ℝ=>y^2+t^2) h=star X*X := by rw [gram_shift h sa,cfc_const_add _ _ h (by fun_prop) sa,Algebra.algebraMap_eq_smul_one]; congr 1; exact cfc_pow id 2 h (by fun_prop) sa |>.trans (by rw [cfc_id _ _ sa])
  rw [lorentzian,cfc_inv (fun s : ℝ=>y^2+s^2) h (fun _ _=>by positivity) (by fun_prop) sa,eq,inverse_product u.star u,inverse_star u]

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma resolvent_norm (h : A) (sa : IsSelfAdjoint h) {y : ℝ} (hy : 0<y) : ‖(shift h y)⁻¹ʳ‖≤y⁻¹ := by
  have g : ‖lorentzian h y‖≤(y⁻¹)^2 := by
    apply norm_cfc_le (sq_nonneg _); intro s _; rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<(y^2+s^2)⁻¹),inv_pow]; exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg s))
  rw [←resolvent_gram h sa hy,CStarRing.norm_self_mul_star] at g
  nlinarith only [g,norm_nonneg ((shift h y)⁻¹ʳ),inv_pos.mpr hy]

lemma lorentzian_lower (h : A) (sa : IsSelfAdjoint h) {y B : ℝ} (hy : 0<y) (bound : ‖h‖≤B) :
    (y^2+B^2)⁻¹ • (1:A) ≤lorentzian h y := by
  have ct : Continuous (fun t : ℝ=>(y^2+t^2)⁻¹) := (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t=>(add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg t)).ne')
  rw [←Algebra.algebraMap_eq_smul_one]; apply algebraMap_le_cfc _ _ h _ ct.continuousOn sa
  intro s hs; have sb : |s|≤B := (spectrum.norm_le_norm_of_mem hs).trans bound
  apply inv_anti₀ (by positivity); apply add_le_add_right; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) sb 2

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
/-- The anti-Hermitian part controls compressed inverses even though the
compression of the resolvent need not be normal. -/
lemma resolvent_jump (h : A) (sa : IsSelfAdjoint h) {y : ℝ} (hy : 0<y) :
    star (shift h y)⁻¹ʳ-(shift h y)⁻¹ʳ=(((2*y:ℝ):ℂ)*Complex.I) • lorentzian h y := by
  let X := shift h y; let R := X⁻¹ʳ; have u : IsUnit X := shift_unit sa hy
  have jump : X-star X=(((2*y:ℝ):ℂ)*Complex.I) • (1:A) := by
    dsimp [X,shift]; rw [star_sub,star_smul,star_one,sa.star_eq,show star ((y:ℂ)*Complex.I)= -((y:ℂ)*Complex.I) by simp,neg_smul]; rw [show ((2*y:ℝ):ℂ)*Complex.I=(y:ℂ)*Complex.I+((y:ℂ)*Complex.I) by push_cast; ring,add_smul]; abel
  have sr : star X*star R=1 := by simpa only [star_mul,star_one] using congrArg star (Ring.inverse_mul_cancel _ u)
  have r : R*(X-star X)*star R=star R-R := by rw [mul_sub,sub_mul,Ring.inverse_mul_cancel _ u,one_mul,mul_assoc,sr,mul_one]
  rw [←resolvent_gram h sa hy]; change star R-R=_ • (R*star R); rw [←r,jump,mul_smul_comm,mul_one,smul_mul_assoc]

end SynchronousBinary.Six.Path.LogTrace
