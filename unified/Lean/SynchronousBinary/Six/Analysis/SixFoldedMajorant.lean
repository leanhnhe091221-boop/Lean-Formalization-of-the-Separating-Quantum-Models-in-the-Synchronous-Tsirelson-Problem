import SynchronousBinary.Six.Pencils.SixResolventFolding

/-! A rank-free integrable majorant for each folded deletion. The trace factor
is the trace of the *deleted* identity. The large-height estimate is quadratic
in `1/y`, which is essential for integrability on the whole positive axis. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Filter MeasureTheory Set
open scoped Real CStarAlgebra ComplexOrder Ring
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

namespace Folding
variable {p : A} (P : Folding p B) (pr : IsStarProjection p)
def scaled (h : A) (y : ℝ) := ((y:ℂ)*Complex.I) • P.project (shift h y)⁻¹ʳ
include pr
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma scaled_norm (h : A) (sa : IsSelfAdjoint h) {y : ℝ} (yp : 0<y) : ‖P.scaled h y‖≤1 := by
  rw [scaled,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
  exact (mul_le_mul_of_nonneg_left ((P.project_norm pr _).trans (resolvent_norm h sa yp)) yp.le).trans_eq (mul_inv_cancel₀ yp.ne')

lemma scaled_accretive [Nontrivial A] (h : A) (sa : IsSelfAdjoint h) {y H : ℝ} (yp : 0<y) (bd : ‖h‖≤H) :
    (2*(y^2/(y^2+H^2))) • (1:B) ≤ star (P.scaled h y)+P.scaled h y := by
  let c := (y:ℂ)*Complex.I; let R := (shift h y)⁻¹ʳ
  have cs : star c= -c := by simp [c]
  have factor : (-c)*(((2*y:ℝ):ℂ)*Complex.I)=((2*y^2:ℝ):ℂ) := by dsimp [c]; push_cast; linear_combination -(2*(y:ℂ)^2)*Complex.I_mul_I
  have e : star (P.scaled h y)+P.scaled h y=(2*y^2) • P.project (lorentzian h y) := by
    change star (c • P.project R)+c • P.project R=_
    rw [star_smul,cs,←P.project_star pr]
    rw [show (-c) • P.project (star R)+c • P.project R=(-c) • P.project (star R-R) by rw [map_sub,smul_sub,neg_smul,neg_smul]; abel,resolvent_jump h sa yp,map_smul,smul_smul,factor,Complex.coe_smul]
  have hl := P.project_mono pr (lorentzian_lower h sa yp bd)
  rw [P.project.map_smul_of_tower,P.project_one pr] at hl
  rw [e,show 2*(y^2/(y^2+H^2))=(2*y^2)*(y^2+H^2)⁻¹ by ring,←smul_smul]
  exact smul_le_smul_of_nonneg_left hl (by positivity)

/-- Padded and normalized forms, and the `L¹` bound in a fixed trace. -/
theorem scaled_bound [Nontrivial A] [Nontrivial B] (τ : A →L[ℝ] ℝ) (σ : B →L[ℝ] ℝ) (mono : Monotone σ) (cyc : ∀ a b,σ (a*b)=σ (b*a))
    (pres : ∀ b,τ (P.embed b)=σ b) (h : A) (sa : IsSelfAdjoint h) {y H : ℝ} (yp : 0<y) (bd : ‖h‖≤H) :
    determinant τ (compressed p h y)=determinant σ (P.scaled h y)-log y*σ 1 ∧
    |determinant σ (P.scaled h y)|≤σ 1*(2*Potential.scalar H y) := by
  let r := y^2/(y^2+H^2); have rp : 0<r := by dsimp [r]; positivity
  let c := (y:ℂ)*Complex.I; have cn : c≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr yp.ne') Complex.I_ne_zero
  have cval : ‖c‖=y := by simp only [c,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
  let x := P.project (shift h y)⁻¹ʳ
  have acc := P.scaled_accretive pr h sa yp bd
  have ux := accretive_unit _ rp acc
  have li : IsUnit (c • (1:B)) := by rw [←Algebra.algebraMap_eq_smul_one]; exact (IsUnit.mk0 c cn).map (algebraMap ℂ B)
  have xx : (c • (1:B))*x=P.scaled h y := by rw [smul_mul_assoc,one_mul]; rfl
  have u : IsUnit x := by
    have hx : IsUnit ((c • (1:B))*x) := xx ▸ ux; have h' := li.unit⁻¹.isUnit.mul hx
    simpa only [←Ring.inverse_unit,IsUnit.unit_spec,←mul_assoc,Ring.inverse_mul_cancel _ li,one_mul] using h'
  have scalar : determinant σ (c • (1:B))=log y*σ 1 := by simpa only [sub_self,add_zero,cval] using (scalar_corner σ (p:=(1:B)) (by exact IsStarProjection.one B) cn).2
  have val := determinant_mul σ cyc li u; rw [xx,scalar] at val
  have abs := accretive_determinant σ mono _ rp acc (P.scaled_norm pr h sa yp)
  have identity : Real.log r= -(2*Potential.scalar H y) := by
    have eq : r=(1+(H/y)^2)⁻¹ := by dsimp [r]; field_simp
    rw [eq,Real.log_inv]; unfold Potential.scalar; ring
  rw [identity] at abs
  exact ⟨(P.fill_det pr τ σ pres u).trans (by linarith only [val]),by rw [abs_of_nonpos abs.2]; linarith only [abs.1]⟩

end Folding
end SynchronousBinary.Six.Path.LogTrace
