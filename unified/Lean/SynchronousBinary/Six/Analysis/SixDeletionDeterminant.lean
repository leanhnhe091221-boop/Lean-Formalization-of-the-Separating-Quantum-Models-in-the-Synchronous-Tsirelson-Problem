import SynchronousBinary.Six.Analysis.SixJacobiCompression

/-! Determinant change under deleting a projection from a self-adjoint
pencil at positive imaginary height. The factor of `log y` is multiplied by
the trace of precisely the deleted projection, not the full matrix size. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Complex Filter
open scoped Real Topology CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

def remove (p h : A) := (1-p)*h*(1-p)
omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma remove_sa (p h : A) (pr : IsStarProjection p) (sa : IsSelfAdjoint h) : IsSelfAdjoint (remove p h) := by
  change star ((1-p)*h*(1-p))=_; rw [star_mul,star_mul,pr.one_sub.isSelfAdjoint.star_eq,sa.star_eq,←mul_assoc]; rfl
omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma shift_unit {h : A} (sa : IsSelfAdjoint h) {y : ℝ} (hp : 0<y) : IsUnit (shift h y) := by
  have nz : (y:ℂ)*Complex.I ∉ spectrum ℂ h := fun e=>hp.ne' (by simpa using sa.im_eq_zero_of_mem_spectrum e)
  simpa only [shift,Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp nz

omit [Nontrivial A] in
/-- A single projection carrying a nonzero scalar and its complement
carrying one. This formula still works if either summand vanishes. -/
lemma scalar_corner (τ : A →L[ℝ] ℝ) {p : A} (pr : IsStarProjection p) {c : ℂ} (cn : c≠0) :
    IsUnit (c • p+(1-p)) ∧ determinant τ (c • p+(1-p))=Real.log ‖c‖*τ p := by
  let q := 1-p; have pp := pr.isIdempotentElem.eq; have qq : q*q=q := pr.one_sub.isIdempotentElem.eq
  have pq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,pp,sub_self]
  have qp : q*p=0 := by dsimp [q]; rw [sub_mul,one_mul,pp,sub_self]
  have mult (a b : ℂ) : (a • p+q)*(b • p+q)=(a*b) • p+q := by rw [add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,pp,pq,qp,qq,smul_zero,smul_zero,smul_smul,zero_add,add_zero]
  have unit : IsUnit (c • p+q) := isUnit_iff_exists_and_exists.mpr ⟨⟨c⁻¹ • p+q,by rw [mult,mul_inv_cancel₀ cn,one_smul]; dsimp [q]; abel⟩,⟨c⁻¹ • p+q,by rw [mult,inv_mul_cancel₀ cn,one_smul]; dsimp [q]; abel⟩⟩
  refine ⟨unit,?_⟩
  let X := c • p+q; let H := star X*X; have pos : IsStrictlyPositive H := (unit.star.mul unit).isStrictlyPositive (star_mul_self_nonneg X)
  have gram : H= ‖c‖^2 • p+q := by
    have c2 : star c*c=((‖c‖^2:ℝ):ℂ) := by rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    dsimp only [H,X]; rw [star_add,star_smul,pr.isSelfAdjoint.star_eq,pr.one_sub.isSelfAdjoint.star_eq,mult,c2,Complex.coe_smul]
  have ep : H*p= ‖c‖^2 • p := by rw [gram,add_mul,smul_mul_assoc,pp,qp,add_zero]
  have eq : H*q=(1:ℝ) • q := by rw [gram,add_mul,smul_mul_assoc,pq,smul_zero,qq,zero_add,one_smul]
  have ct : ContinuousOn Real.log (spectrum ℝ H) := Real.continuousOn_log.mono (fun t ht=>(pos.spectrum_pos ht).ne')
  have l := Front.cfc_column H p pos.isSelfAdjoint _ ep Real.log ct; have r := Front.cfc_column H q pos.isSelfAdjoint _ eq Real.log ct
  rw [Real.log_pow] at l; rw [Real.log_one,zero_smul] at r
  have sum : p+q=1 := by dsimp [q]; abel
  change τ (cfc Real.log H)/2=_; rw [←mul_one (cfc Real.log H),←sum,mul_add,l,r,add_zero,map_smul,smul_eq_mul]; push_cast; ring

/-- A concrete Schur deletion identity; both pencil invertibilities follow
from self-adjointness and `y>0`, rather than being additional hypotheses. -/
theorem deletion (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a)
    {p h : A} (pr : IsStarProjection p) (sa : IsSelfAdjoint h) {y : ℝ} (y0 : 0<y) :
    determinant τ (shift (remove p h) y)-determinant τ (shift h y)=Real.log y*τ p+determinant τ (fill p (shift h y)⁻¹ʳ) := by
  let c := (y:ℂ)*Complex.I; have cn : c≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr y0.ne') Complex.I_ne_zero
  let q := 1-p; let X := shift h y; let H := remove p h
  have qq : q*q=q := pr.one_sub.isIdempotentElem.eq
  have pp : p*p=p := pr.isIdempotentElem.eq
  have pq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,pp,sub_self]
  have qp : q*p=0 := by dsimp [q]; rw [sub_mul,one_mul,pp,sub_self]
  have B : fill q X=c • q-H+p := by
    have eq : 1-q=p := by dsimp [q]; abel
    change q*(c • (1:A)-h)*q+(1-q)=_; rw [mul_sub q (c • (1:A)) h,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,qq,eq]; rfl
  have qH : q*H=H := by change q*(q*h*q)=_; rw [←mul_assoc,←mul_assoc,qq]; rfl
  have pH : p*H=0 := by change p*(q*h*q)=_; rw [←mul_assoc,←mul_assoc,pq,zero_mul,zero_mul]
  have fac : (c • p+q)*fill q X=shift H y := by
    rw [B,add_mul,mul_add,mul_add,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,pq,pp,pH,qH,qp,mul_smul_comm,qq,smul_zero,smul_zero,zero_sub,neg_zero,zero_add,add_zero]
    change c • p+(c • q-H)=c • (1:A)-H; rw [←add_sub_assoc,←smul_add,show p+q=1 by dsimp [q]; abel]
  obtain ⟨unit,val⟩ := scalar_corner τ pr cn; have iu := shift_unit (remove_sa p h pr sa) y0
  change IsUnit (c • p+q) at unit
  have pivot : IsUnit (fill q X) := by
    have u : IsUnit ((c • p+q)*fill q X) := fac ▸ iu
    have e := unit.unit⁻¹.isUnit.mul u; simpa only [←Ring.inverse_unit,IsUnit.unit_spec,←mul_assoc,Ring.inverse_mul_cancel _ unit,one_mul] using e
  have s := jacobi τ cyc herm pr (shift_unit sa y0) pivot
  have v := determinant_mul τ cyc unit pivot; change determinant τ ((c • p+q)*fill q X)=_ at v; rw [fac,val,show ‖c‖=y by dsimp [c]; rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos y0]] at v
  change determinant τ (shift H y)-determinant τ X=Real.log y*τ p+determinant τ (fill p X⁻¹ʳ); linarith only [s,v]

end SynchronousBinary.Six.Path.LogTrace
