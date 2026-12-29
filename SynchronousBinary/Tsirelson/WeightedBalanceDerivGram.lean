import SynchronousBinary.Tsirelson.WeightedBalanceDerivMatrix

/-! First variation of the Gram determinant of a linear deformation
restricted to a subspace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem re_trace_adjoint (Z : H →ₗ[ℂ] H) :
    (trace ℂ H (adjoint Z)).re = (trace ℂ H Z).re := by
  let b := stdOrthonormalBasis ℂ H
  rw [trace_eq_matrix_trace ℂ b.toBasis, toMatrix_adjoint, Matrix.trace_conjTranspose,
    trace_eq_matrix_trace ℂ b.toBasis]
  rfl

theorem adjoint_subtype (W : Submodule ℂ H) :
    adjoint W.subtype = W.orthogonalProjectionOnto.toLinearMap := by
  let +nondep : CompleteSpace H := FiniteDimensional.complete ℂ H
  let +nondep : CompleteSpace W := FiniteDimensional.complete ℂ W
  change adjoint (W.subtypeL.toLinearMap) = _
  rw [ContinuousLinearMap.adjoint_toLinearMap,Submodule.adjoint_subtypeL]

theorem trace_restrict (W : Submodule ℂ H) (Z : H →ₗ[ℂ] H) :
    trace ℂ W ((adjoint W.subtype).comp (Z.comp W.subtype)) =
      trace ℂ H (W.starProjection.toLinearMap * Z) := by
  rw [adjoint_subtype,←comp_assoc,trace_comp_comm']
  rfl

theorem gram_expansion (W : Submodule ℂ H) (Z : H →L[ℂ] H) (t : ℝ) :
    let X := (1 + t • Z).toLinearMap.domRestrict W
    let B := Z.toLinearMap.comp W.subtype
    let A := (adjoint W.subtype).comp B
    (adjoint X).comp X =
      (1 : W →ₗ[ℂ] W) + (t:ℂ) • (A + adjoint A) + (t:ℂ)^2 • ((adjoint B).comp B) := by
  dsimp only
  have hX : (1 + t • Z).toLinearMap.domRestrict W =
      W.subtype + (t:ℂ) • (Z.toLinearMap.comp W.subtype) := by
    ext x
    simp [LinearMap.domRestrict]
  have h0 : (adjoint W.subtype).comp W.subtype = 1 := by
    rw [adjoint_subtype]
    exact LinearMap.ext (fun x => W.orthogonalProjectionOnto_mem_subspace_eq_self x)
  rw [hX,map_add,map_smulₛₗ,Complex.conj_ofReal,
    adjoint_comp (adjoint W.subtype),adjoint_adjoint]
  simp only [add_comp,comp_add,smul_comp,comp_smul,h0,smul_add,smul_smul,pow_two]
  abel

theorem normDet_restrict_sq_deriv (W : Submodule ℂ H) (Z : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ => ((1 + t • Z).toLinearMap.domRestrict W).normDet ^ 2)
      (2 * (trace ℂ H (W.starProjection.toLinearMap * Z.toLinearMap)).re) 0 := by
  let B := Z.toLinearMap.comp W.subtype
  let A := (adjoint W.subtype).comp B
  have h : HasDerivAt
      (fun t : ℝ => ((((1 + t • Z).toLinearMap.domRestrict W).normDet ^ 2:ℝ):ℂ))
      (trace ℂ W (A + adjoint A)) 0 := by
    simp only [← RCLike.ofReal_eq_complex_ofReal,LinearMap.normDet_sq,gram_expansion]
    exact quadratic_det_deriv _ _
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt _ (Complex.re (trace ℂ W (A + adjoint A))) _ at hr
  rw [map_add,Complex.add_re,re_trace_adjoint,←two_mul] at hr
  unfold A B at hr
  rw [trace_restrict] at hr
  exact hr

end SynchronousBinary.Tsirelson.Weighted.Balance
