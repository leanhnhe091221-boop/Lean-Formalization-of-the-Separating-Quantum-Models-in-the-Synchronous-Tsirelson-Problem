import SynchronousBinary.Six.Analysis.SixPositiveLogDerivative

/-! The logarithmic determinant along differentiable invertible paths, and
invariance under the square-zero row and column eliminations of the Schur
complement. The trace need not be normalized. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set Filter
open scoped Real Topology CStarAlgebra Ring
def determinant {A : Type*} [CStarAlgebra A] (τ : A →L[ℝ] ℝ) (x : A) := τ (cfc Real.log (star x*x))/2
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem determinant_deriv (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (z w : ℝ→A) {t : ℝ}
    (dz : ∀ s,HasDerivAt z (w s) s) (cw : ContinuousAt w t) (unit : ∀ᶠ s in 𝓝 t,IsUnit (z s)) :
    HasDerivAt (fun s=>determinant τ (z s)) (τ ((z t)⁻¹ʳ*w t)) t := by
  let H := fun s=>star (z s)*z s; let D := fun s=>star (w s)*z s+star (z s)*w s
  have dh (s) : HasDerivAt H (D s) s := (dz s).star.mul (dz s)
  have cd : ContinuousAt D t := (cw.star.mul (dz t).continuousAt).add ((dz t).continuousAt.star.mul cw)
  have positive := unit.mono (fun s hs=>(hs.star.mul hs).isStrictlyPositive (star_mul_self_nonneg (z s)))
  have h := (positive_deriv τ cyc H D dh cd positive).div_const 2
  let b := (z t)⁻¹ʳ; let a := z t; let v := w t
  have ua : IsUnit a := unit.self_of_nhds; have ab : a*b=1 := Ring.mul_inverse_cancel _ ua; have ba : b*a=1 := Ring.inverse_mul_cancel _ ua
  have sb : star b*star a=1 := by simpa only [star_mul,star_one] using congrArg star ab
  have inv : (star a*a)⁻¹ʳ=b*star b := by
    apply (ua.star.mul ua).mul_left_inj.mp; rw [Ring.inverse_mul_cancel _ (ua.star.mul ua),mul_assoc _ (star b),←mul_assoc (star b),sb,one_mul,ba]
  have e : τ ((H t)⁻¹ʳ*D t)/2=τ (b*v) := by
    change τ ((star a*a)⁻¹ʳ*(star v*a+star a*v))/2=_; rw [inv,mul_add,map_add]
    have lhs : τ (b*star b*(star v*a))=τ (b*v) := by
      rw [←mul_assoc (b*star b),cyc _ a,←mul_assoc a,←mul_assoc a,ab,one_mul,←star_mul,herm,cyc]
    have rhs : b*star b*(star a*v)=b*v := by rw [mul_assoc b,←mul_assoc (star b),sb,one_mul]
    rw [lhs,rhs]; ring
  exact e ▸ h

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
private lemma nilUnit {N : A} (nil : N*N=0) (t : ℝ) : IsUnit (1+t • N) ∧ (1+t • N)⁻¹ʳ=1-t • N := by
  let n := t • N; have sq : n*n=0 := by dsimp [n]; rw [smul_mul_assoc,mul_smul_comm t N,nil,smul_zero,smul_zero]
  have ab : (1+n)*(1-n)=1 := by rw [mul_sub,mul_one,add_mul,one_mul,sq,add_zero,add_sub_cancel_right]
  have ba : (1-n)*(1+n)=1 := by rw [sub_mul,one_mul,mul_add,mul_one,sq,add_zero,add_sub_cancel_right]
  have un : IsUnit (1+n) := isUnit_iff_exists_and_exists.mpr ⟨⟨_,ab⟩,⟨_,ba⟩⟩
  exact ⟨un,un.mul_left_inj.mp ((Ring.inverse_mul_cancel _ un).trans ba.symm)⟩

/-- Multiplication on either side by `1+N` has no effect on the logarithmic
determinant when `N` is a traceless strictly off-diagonal elimination. -/
theorem shear (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) {N X : A} (nil : N*N=0) (tr : τ N=0) (u : IsUnit X) :
    determinant τ ((1+N)*X)=determinant τ X ∧ determinant τ (X*(1+N))=determinant τ X := by
  let f := fun s : ℝ=>1+s • N
  have df (s) : HasDerivAt f N s := by simpa only [f,id_eq,one_smul,zero_add,Pi.add_def] using (hasDerivAt_const s (1:A)).add ((hasDerivAt_id s).smul_const N)
  have un (s) : IsUnit (f s) := (nilUnit nil s).1
  have invN (s) : (f s)⁻¹ʳ*N=N := by rw [(nilUnit nil s).2,sub_mul,one_mul,smul_mul_assoc,nil,smul_zero,sub_zero]
  have prod {a b : A} (p : IsUnit a) (q : IsUnit b) : (a*b)⁻¹ʳ=b⁻¹ʳ*a⁻¹ʳ := by
    apply (p.mul q).mul_left_inj.mp; rw [Ring.inverse_mul_cancel _ (p.mul q),mul_assoc _ a⁻¹ʳ,←mul_assoc a⁻¹ʳ,Ring.inverse_mul_cancel _ p,one_mul,Ring.inverse_mul_cancel _ q]
  have constant (v : ℝ→ℝ) (h : ∀ s,HasDerivAt v 0 s) := is_const_of_deriv_eq_zero (fun s=>(h s).differentiableAt) (fun s=>(h s).deriv) 1 0
  constructor
  · let v := fun s=>determinant τ (f s*X)
    have der (s : ℝ) : HasDerivAt v 0 s := by
      have h := determinant_deriv τ cyc herm (fun s=>f s*X) (fun _=>N*X) (t:=s) (fun y=>(df y).mul_const X) continuousAt_const (Eventually.of_forall (fun y=>(un y).mul u))
      rw [prod (un s) u,mul_assoc X⁻¹ʳ,←mul_assoc (f s)⁻¹ʳ,invN,←mul_assoc,cyc _ X,←mul_assoc X,Ring.mul_inverse_cancel _ u,one_mul,tr] at h; exact h
    simpa only [v,f,one_smul,zero_smul,add_zero,one_mul] using constant v der
  · let v := fun s=>determinant τ (X*f s)
    have der (s : ℝ) : HasDerivAt v 0 s := by
      have h := determinant_deriv τ cyc herm (fun s=>X*f s) (fun _=>X*N) (t:=s) (fun y=>(df y).const_mul X) continuousAt_const (Eventually.of_forall (fun y=>u.mul (un y)))
      rw [prod u (un s),mul_assoc (f s)⁻¹ʳ,←mul_assoc X⁻¹ʳ,Ring.inverse_mul_cancel _ u,one_mul,invN,tr] at h; exact h
    simpa only [v,f,one_smul,zero_smul,add_zero,mul_one] using constant v der

end SynchronousBinary.Six.Path.LogTrace
