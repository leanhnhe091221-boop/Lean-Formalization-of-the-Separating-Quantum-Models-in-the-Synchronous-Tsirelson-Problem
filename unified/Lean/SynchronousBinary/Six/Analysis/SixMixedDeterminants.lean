import SynchronousBinary.Six.Analysis.SixFoldedDeterminant

/-! Four-term comparison in the original C*-algebra. The imaginary scalar
is a multiple of its identity; the cancelled scalar log is weighted by the
possibly unnormalized trace of that identity. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set MeasureTheory Potential
open scoped Real ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

def shift (x : A) (y : ℝ) := ((y:ℂ)*Complex.I) • (1:A)-x
omit [Nontrivial A] in
lemma gram_shift (x : A) (sa : IsSelfAdjoint x) (y : ℝ) : star (shift x y)*shift x y=(y^2:ℝ) • (1:A)+x^2 := by
  let c := (y:ℂ)*Complex.I; have cstar : star c= -c := by simp [c]
  have c2 : (-c)*c=((y^2:ℝ):ℂ) := by dsimp [c]; push_cast; linear_combination -(y:ℂ)^2*Complex.I_mul_I
  simp only [shift,star_sub,star_smul,star_one,sa.star_eq,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,←sq]
  change c • (star c • (1:A)-x)-(star c • x-x^2)=_; rw [smul_sub,smul_smul,mul_comm c (star c),cstar,c2,neg_smul,Complex.coe_smul]; abel

omit [Nontrivial A] in
/-- `log Δ(iy-x)` equals the scalar logarithm plus the positive-part
potential, for any self-adjoint `x` and positive `y`. -/
theorem shift_formula (τ : A →L[ℝ] ℝ) (x : A) (sa : IsSelfAdjoint x) {y : ℝ} (hy : 0<y) :
    determinant τ (shift x y)=log y*τ 1+τ (operator x y) := by
  let f := fun t : ℝ=>y^2+t^2
  have pos (s : ℝ) : 0<f s := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg s)
  have ct : Continuous f := continuous_const.add (continuous_id.pow 2)
  have ff : cfc f x=(y^2) • (1:A)+x^2 := by rw [show f=(fun t : ℝ=>y^2+(id t)^2) from rfl,cfc_const_add _ _ x (by fun_prop) sa,Algebra.algebraMap_eq_smul_one,cfc_pow id 2 x (by fun_prop) sa,cfc_id _ _ sa]
  have scalar_id (s : ℝ) : (Real.log ∘ f) s=2*log y+2*scalar s y := by
    have e : f s=y^2*(1+(s/y)^2) := by dsimp [f]; field_simp
    rw [Function.comp_apply,e,Real.log_mul (by positivity) (by positivity),Real.log_pow]; dsimp [scalar]; ring
  have sc : Continuous (fun s : ℝ=>scalar s y) := (((continuous_id.div_const y).pow 2).const_add 1 |>.log (fun t=>(by positivity : 0<1+(t/y)^2).ne')).div_const 2
  have g : ContinuousOn log (f '' spectrum ℝ x) := Real.continuousOn_log.mono (by rintro s ⟨t,_,rfl⟩; exact (pos t).ne')
  rw [determinant,gram_shift x sa,←ff,←cfc_comp log f x sa g ct.continuousOn,funext scalar_id,cfc_const_add (2*log y) (fun t=>2*scalar t y) x (continuous_const.mul sc).continuousOn sa,cfc_const_mul 2 (fun s=>scalar s y) x sc.continuousOn,Algebra.algebraMap_eq_smul_one,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; dsimp [operator]; ring

/-- Finite-wall four-term identity before Schur elimination. No asymptotic or
rank bound, and no factor depending on the number of sites is assumed. -/
theorem mixed_determinants (τ : A →L[ℝ] ℝ) (both left right free : A) (sb : IsSelfAdjoint both) (sl : IsSelfAdjoint left) (sr : IsSelfAdjoint right) (sf : IsSelfAdjoint free)
    (cancel : τ both-τ left-τ right+τ free=0) :
    τ both⁺-τ left⁺-τ right⁺+τ free⁺=(∫ y in Ioi 0,determinant τ (shift both y)-determinant τ (shift left y)-determinant τ (shift right y)+determinant τ (shift free y))/π := by
  rw [mixed_trace τ both left right free sb sl sr sf cancel]; congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro y hy
  dsimp only; rw [shift_formula τ both sb hy,shift_formula τ left sl hy,shift_formula τ right sr hy,shift_formula τ free sf hy]; ring

end SynchronousBinary.Six.Path.LogTrace
