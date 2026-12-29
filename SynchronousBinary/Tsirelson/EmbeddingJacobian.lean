import SynchronousBinary.Tsirelson.EmbeddingFrameAt

/-! The selected gap Jacobian in physical coordinates. The derivative
can be computed at a single field using its normalized eigenvectors.
The expression therefore does not depend on the local continuation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold.Physical
open Filter Topology _root_.SynchronousBinary.Tsirelson.Word
open Matrix Rigid AppendixA ScalarTrace
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {x : GapVector} {f : Option (Fin 8) → Site n}
  {V : GapVector → Rigid.Mat n} {r : GapVector → Site n → ℝ}

private theorem diag_tangent (U A B T : Rigid.Mat n) (e d : Site n → ℝ)
    (ho : Uᵀ * U = 1) (ha : A.IsSymm) (he : A * U = U * diagonal e)
    (ht : B * U + A * T = T * diagonal e + U * diagonal d) (i : Site n) :
    (Uᵀ * B * U) i i = d i := by
  have hh := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,diagonal_transpose,ha] at hh
  have hz := congrArg (fun X => Uᵀ * X) ht
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hh,ho,one_mul] at hz
  rw [Matrix.mul_assoc (diagonal e)] at hz
  have h := congrArg (fun X : Rigid.Mat n => X i i) hz
  simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,diagonal_apply_eq] at h
  linarith

/-- The first variation of a simple root, in the original physical basis. -/
theorem root_tangent (hr : AnalyticAt ℝ r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y)
    (v : GapVector) (i : Site n) :
    fderiv ℝ r x v i = ((V x)ᵀ * fderiv ℝ (atField n) x v * V x) i i := by
  let K := atField n
  let T := path x v
  have h := hb.self_of_nhds
  have hd := path_derivative x v
  have hm : x = path x v 0 := (path_zero x v).symm
  have hk : HasDerivAt (K ∘ T) (fderiv ℝ K x v) 0 :=
    (atField_analytic h.adm).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hd hm
  have hv : HasDerivAt (V ∘ T) (fderiv ℝ V x v) 0 :=
    h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hd hm
  have hr' : HasDerivAt (r ∘ T) (fderiv ℝ r x v) 0 :=
    hr.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hd hm
  have he : HasDerivAt (fun t => diagonal (r (T t))) (diagonal (fderiv ℝ r x v)) 0 :=
    (Matrix.diagonalLinearMap (Site n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hr'
  have ht : Tendsto T (𝓝 0) (𝓝 x) := by simpa [T] using hd.continuousAt.tendsto
  have eq : (fun t => (K ∘ T) t * (V ∘ T) t) =ᶠ[𝓝 0]
      (fun t => (V ∘ T) t * diagonal (r (T t))) :=
    (ht.eventually hb).mono fun _ hy => hy.eigen
  have hu := (hk.fun_mul hv).unique ((hv.fun_mul he).congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,T,path_zero] at hu
  exact (diag_tangent _ _ _ _ _ _ h.orth (atField_symmetric n x) h.eigen hu i).symm

def gapJacobian (x : GapVector) (U : Rigid.Mat n) (f : Option (Fin 8) → Site n) :
    Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  let B := Uᵀ * fderiv ℝ (atField n) x (Pi.single j 1) * U
  B (f (some i)) (f (some i)) - B (f none) (f none)

theorem gapJacobian_eq (hr : AnalyticAt ℝ r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y)
    (f : Option (Fin 8) → Site n) :
    gapJacobian x (V x) f = LinearMap.toMatrix' (fderiv ℝ (selected r f) x).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  let D := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site n => ℝ) (f (some i))) -
    ContinuousLinearMap.proj (f none)
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) i
  have h₁ := P.hasFDerivAt.comp x (selected_analytic (f := f) hr).differentiableAt.hasFDerivAt
  have h₂ := D.hasFDerivAt.comp x hr.differentiableAt.hasFDerivAt
  have h := congrArg (fun L : GapVector →L[ℝ] ℝ => L (Pi.single j 1)) (h₁.unique h₂)
  change fderiv ℝ (selected r f) x (Pi.single j 1) i =
    fderiv ℝ r x (Pi.single j 1) (f (some i)) - fderiv ℝ r x (Pi.single j 1) (f none) at h
  rw [root_tangent hr hb,root_tangent hr hb] at h
  exact h.symm

theorem gapJacobian_injective (hr : AnalyticAt ℝ r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y)
    (hd : (gapJacobian x (V x) f).det ≠ 0) : Function.Injective (fderiv ℝ (selected r f) x) := by
  rw [gapJacobian_eq hr hb] at hd
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  intro u v he
  exact hi (by simpa using he)

end SynchronousBinary.Tsirelson.Threshold.Physical
