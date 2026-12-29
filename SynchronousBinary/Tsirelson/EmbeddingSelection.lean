import SynchronousBinary.Tsirelson.ThresholdTargets
import SynchronousBinary.Tsirelson.BandHull
import SynchronousBinary.Tsirelson.RigidTraceMatrix
import SynchronousBinary.Tsirelson.ResponseFace

/-! §12.2. Finite-dimensional selection at a prescribed accuracy.

Mark a maximizing spectral projection for each hinge in (11.5).
This reduces the selection to finitely many ordinary projection moments.
Replicate the selected tuple before forgetting the marked projections.
The precision is arbitrary even for a moving collection of thresholds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Filter Topology TracialPositivePart Threshold Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra Kronecker

variable {n d : ℕ}

/-- Realize the same finite list of moments in a size divisible by d. -/
theorem multiple_size {ι : Type} {m : Moments ι} (hm : MatrixRealizable m) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : ι → CMatrix (d*k), (∀ i, IsStarProjection (P i)) ∧
      m = fun i j => (matrixTrace (d*k) (P i * P j)).re := by
  obtain ⟨k,hk,Q,hQ,rfl⟩ := hm
  let P (i : ι) := (1 : CMatrix d) ⊗ₖ Q i
  let e : Fin (d*k) ≃ Fin d × Fin k := finProdFinEquiv.symm
  refine ⟨k,hk,fun i => (P i).submatrix e e,?_,?_⟩
  · intro i
    constructor
    · change (P i).submatrix e e * (P i).submatrix e e = _
      rw [Matrix.submatrix_mul_equiv]
      simp [P,← Matrix.mul_kronecker_mul,(hQ i).1]
    · change ((P i).submatrix e e).conjTranspose = _
      rw [Matrix.conjTranspose_submatrix]
      simp [P,Matrix.conjTranspose_kronecker,(hQ i).2]
  · funext i j
    rw [matrixTrace_eq,normalizedTrace,Complex.div_natCast_re,Matrix.submatrix_mul_equiv,
      trace_submatrix_equiv]
    simp only [P,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.trace_kronecker,
      Matrix.trace_one,Fintype.card_fin,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,matrixMoments,Nat.cast_mul]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp

private def markedScore (C : Data 4) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)
    (m : Moments (Fin 4 ⊕ Fin n)) : ℝ :=
  ((∑ j, ∑ i ∈ Finset.Iio j, C i j * m (.inl i) (.inl j)) +
    ∑ i, b i * m (.inl i) (.inl i)) +
    -a * ∑ k, ((∑ i, m (.inr k) (.inl i)) - y k * m (.inr k) (.inr k))

private theorem markedScore_eq {A : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (C : Data 4) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)
    (P : Fin 4 ⊕ Fin n → A) (hp : ∀ i, IsStarProjection (P i)) :
    markedScore C b a y (fun i j => (τ (P i * P j)).re) =
      baseScore τ C b (fun i => P (.inl i)) +
      -a * ∑ k, (τ (P (.inr k) * ((∑ i, P (.inl i)) - y k • (1 : A)))).re := by
  simp only [markedScore,baseScore,mul_sub,mul_smul_comm,mul_one,← Complex.coe_smul,
    Finset.mul_sum,map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,
    map_sum,Complex.re_sum,fun i => (hp i).isIdempotentElem.eq]

/-- No monotonicity of the threshold list is needed for approximate
selection. The comparison on the limit algebra is pointwise. -/
theorem finite_threshold (hd : 0 < d) (w : Band.System) (hw : w ∈ Band.matrixLimits)
    (C : Data 4) (b : Fin 4 → ℝ) {a : ℝ} (ha : 0 ≤ a) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : Fin 4 → CMatrix (d*k), (∀ i, IsStarProjection (P i)) ∧
      thresholdScore (matrixTrace (d*k)) C b a y P <
        thresholdScore w.2.trace C b a y w.2.projections + ε := by
  choose Q hq he _ using fun k : Fin n => positive_part_trace_maximum
    w.2.algebra w.2.trace w.2.cyclic (Band.sumOp w - y k • (1 : w.2.algebra.toStarSubalgebra))
    ((Band.sum_nonneg w).isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))
  let R : Fin 4 ⊕ Fin n → w.2.algebra.toStarSubalgebra := Sum.elim w.2.projections Q
  have hr : ∀ i, IsStarProjection (R i) := by
    rintro (i|k)
    · exact w.2.isProjection i
    · exact hq k
  let m : Moments (Fin 4 ⊕ Fin n) := fun i j => (w.2.trace (R i * R j)).re
  let f := markedScore C b a y
  have hf : Continuous f := by unfold f markedScore; fun_prop
  have eq : f m = thresholdScore w.2.trace C b a y w.2.projections := by
    rw [show f m = _ from markedScore_eq w.2.trace C b a y R hr]
    simp only [R, Sum.elim_inl, Sum.elim_inr, thresholdScore, penalty]
    exact congrArg (_ + ·) (congrArg (-a * ·)
      (Finset.sum_congr rfl (fun k _ => congrArg (fun u => (w.2.trace u).re) (he k))))
  have hm : f m ∈ closure (f '' {p | MatrixRealizable p}) :=
    mem_closure_image hf.continuousAt (Band.moment_in_hull w hw R hr)
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hm ε hε
  obtain ⟨k,hk,T,hT,rfl⟩ := multiple_size hp hd
  refine ⟨k,hk,fun i => T (.inl i),fun i => hT _,?_⟩
  rw [Real.dist_eq,abs_lt] at h
  rw [← eq]
  apply lt_of_le_of_lt _ (show f (fun i j => (matrixTrace (d*k) (T i * T j)).re) <
    f m + ε from by linarith only [h.1])
  rw [show f _ = _ from markedScore_eq (matrixTrace _) C b a y T hT]
  unfold thresholdScore penalty
  apply add_le_add_right
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  refine Finset.sum_le_sum fun i _ => projection_pairing_le_posPart _ ?_ _ _ (hT _) ?_
  · intro X Y
    rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  · have hs : 0 ≤ ∑ j, T (.inl j) := Finset.sum_nonneg fun j _ => (hT _).nonneg
    exact hs.isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))

end SynchronousBinary.Tsirelson.Response
