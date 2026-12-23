import SynchronousBinary.Six.Analysis.SixMixedDeterminants

/-! Multiplicativity of the logarithmic determinant on all invertibles, with
a possibly unnormalized trace. The positive path `(1-t)^2 + t^2 H` is
invertible on the whole real line, so no path-connectedness assumption on
the group of invertibles or on its unitary part is needed. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Filter
open scoped Real Topology CStarAlgebra Ring ComplexOrder
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma inverse_product {a b : A} (p : IsUnit a) (q : IsUnit b) : (a*b)⁻¹ʳ=b⁻¹ʳ*a⁻¹ʳ := by
  apply (p.mul q).mul_left_inj.mp; rw [Ring.inverse_mul_cancel _ (p.mul q),mul_assoc _ a⁻¹ʳ,←mul_assoc a⁻¹ʳ,Ring.inverse_mul_cancel _ p,one_mul,Ring.inverse_mul_cancel _ q]

omit [Nontrivial A] in
private lemma gram_path {H : A} (h : IsStrictlyPositive H) (t : ℝ) : IsStrictlyPositive ((1-t)^2 • (1:A)+t^2 • H) := by
  by_cases e : t=0
  · simp [e]
  have ps : 0<t^2 := sq_pos_of_ne_zero e
  have base : IsStrictlyPositive (t^2 • H) := ((show IsUnit (t^2 • H) by rw [Algebra.smul_def]; exact ((IsUnit.mk0 _ ps.ne').map (algebraMap ℝ A)).mul h.isUnit)).isStrictlyPositive (smul_nonneg ps.le h.nonneg)
  have le : t^2 • H≤(1-t)^2 • (1:A)+t^2 • H := le_add_of_nonneg_left (smul_nonneg (sq_nonneg _) zero_le_one)
  exact (CStarAlgebra.isUnit_of_le _ le base).isStrictlyPositive (base.nonneg.trans le)

/-- Tracial congruence formula for the operator logarithm on the positive
cone. The derivative of the real-valued function is taken *after* the trace. -/
theorem log_congruence (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) {H b : A} (h : IsStrictlyPositive H) (ub : IsUnit b) :
    τ (cfc Real.log (star b*H*b))=τ (cfc Real.log H)+τ (cfc Real.log (star b*b)) := by
  let x := fun t : ℝ=>(1-t)^2 • (1:A)+t^2 • H
  let v := fun t : ℝ=> (2*(t-1)) • (1:A)+(2*t) • H
  have dx (t : ℝ) : HasDerivAt x (v t) t := by
    have a := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 2).smul_const (1:A)
    have c := ((hasDerivAt_id t).pow 2).smul_const H
    convert! a.add c using 1; simp only [v,id_eq,Pi.sub_apply,Nat.cast_ofNat,zero_sub,mul_neg,mul_one]; ring_nf
  have pos (t) : IsStrictlyPositive (x t) := gram_path h t
  have cv : Continuous v := by dsimp [v]; fun_prop
  let z := fun t=>star b*x t*b; let w := fun t=>star b*v t*b
  have dz (t) : HasDerivAt z (w t) t := ((dx t).const_mul (star b)).mul_const b
  have cw : Continuous w := (continuous_const.mul cv).mul continuous_const
  let f := fun t=>τ (cfc Real.log (z t))-τ (cfc Real.log (x t))
  have df (t) : HasDerivAt f 0 t := by
    have l := positive_deriv τ cyc z w dz cw.continuousAt (t:=t) (Eventually.of_forall (fun s=>ub.isStrictlyPositive_star_left_conjugate_iff.mpr (pos s)))
    have r := positive_deriv τ cyc x v dx cv.continuousAt (t:=t) (Eventually.of_forall pos)
    have eq : τ ((z t)⁻¹ʳ*w t)=τ ((x t)⁻¹ʳ*v t) := by
      dsimp only [z,w]; rw [inverse_product (ub.star.mul (pos t).isUnit) ub,inverse_product ub.star (pos t).isUnit]
      simp only [mul_assoc]; rw [←mul_assoc (star b)⁻¹ʳ (star b),Ring.inverse_mul_cancel _ ub.star,one_mul,←mul_assoc _ (v t),←mul_assoc,cyc _ b,←mul_assoc b,Ring.mul_inverse_cancel _ ub,one_mul]
    simpa only [f,Pi.sub_def,eq,sub_self] using l.sub r
  have out := is_const_of_deriv_eq_zero (fun t=>(df t).differentiableAt) (fun t=>(df t).deriv) 1 0
  simp only [f,x,z,sub_self,zero_pow (by decide : 2≠0),one_pow,zero_smul,one_smul,zero_add,sub_zero,add_zero,mul_one,cfc_apply_one,Real.log_one,map_zero] at out
  linarith only [out]

theorem determinant_mul (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) {a b : A} (ua : IsUnit a) (ub : IsUnit b) :
    determinant τ (a*b)=determinant τ a+determinant τ b := by
  have h := log_congruence τ cyc ((ua.star.mul ua).isStrictlyPositive (star_mul_self_nonneg a)) ub
  simp only [determinant,star_mul,mul_assoc] at h ⊢; linarith only [h]

end SynchronousBinary.Six.Path.LogTrace
