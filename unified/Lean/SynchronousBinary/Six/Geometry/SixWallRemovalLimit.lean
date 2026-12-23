import SynchronousBinary.Six.Geometry.SixWallIntegrands

/-! Receding-wall convergence of the folded determinant integral, uniform
across sequences of different finite tracial models. The norm error at a
fixed height and the integrable majorant both ignore the ambient path size. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Filter MeasureTheory Set Finset Real LogTrace Dispersion
open scoped Topology CStarAlgebra ComplexOrder Real Classical
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {I : K→Type} [∀ k,Fintype (I k)]

structure WallTest (I : K→Type) [∀ k,Fintype (I k)] where
  A : Type
  [cstar : CStarAlgebra A]
  [poset : PartialOrder A]
  [ordered : StarOrderedRing A]
  [nontrivial : Nontrivial A]
  trace : A →L[ℝ] ℝ
  cyc : ∀ x y,trace (x*y)=trace (y*x)
  herm : ∀ x,trace (star x)=trace x
  normalized : trace 1=1
  pos : Monotone trace
  contract : ∀ x,|trace x|≤‖x‖
  labels : ∀ k,Resolution (I k) A
attribute [instance] WallTest.cstar WallTest.poset WallTest.ordered WallTest.nontrivial

structure Expanding (I : K→Type) (offset : ∀ k,I k→ℤ) where
  m : ℕ→ℕ
  pos : ∀ n,0<m n
  site : ∀ n k,I k→Fin (m n)
  origin : ℕ→ℤ
  coord : ∀ n k i,((site n k i).val:ℤ)=origin n+offset k i
  disjoint : ∀ n k l,k≠l → ∀ i j,site n k i≠site n l j
  left : ∀ k i,Tendsto (fun n=>(site n k i).val+1) atTop atTop
  right : ∀ k i,Tendsto (fun n=>m n-(site n k i).val) atTop atTop

variable {offset : ∀ k,I k→ℤ} (W : Expanding I offset) {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2)
include W h0 hπ
lemma fixed_height (M : ℕ→WallTest I) {y : ℝ} (yp : 0<y) :
    Tendsto (fun n=>freeIntegrand (M n).trace (M n).labels offset θ y-finiteIntegrand (M n).trace (M n).labels (W.site n) θ y) atTop (𝓝 0) := by
  let z := zeta θ y; let r := y^2/(y^2+4^2)
  let D := fun n=>y*rowBound z y (W.site n)
  have ez : Tendsto D atTop (𝓝 0) := by simpa only [D,mul_zero] using (rowBound_zero W.site (zeta_spec h0 hπ yp).2.1 y W.left W.right).const_mul y
  have a := (ez.const_mul r⁻¹).eventually (gt_mem_nhds (by simp : r⁻¹*0<1/2))
  have b := ez.const_mul (2*(Fintype.card K:ℝ)*r⁻¹); rw [mul_zero] at b
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr; apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ b
  filter_upwards [a] with n hn; let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩
  exact single_point_error (M n).trace (M n).labels (W.site n) (W.disjoint n) offset (W.origin n) (W.coord n) (M n).cyc (M n).herm (M n).contract h0 hπ yp hn.le

def wallMajor (K : Type) [Fintype K] (y : ℝ) := (Fintype.card K:ℝ)*(2*Potential.scalar 4 y)
lemma free_control (M : WallTest I) : IntegrableOn (freeIntegrand M.trace M.labels offset θ) (Ioi 0) ∧
    ∀ y>0, |freeIntegrand M.trace M.labels offset θ y|≤wallMajor K y := by
  let f := fun n=>finiteIntegrand M.trace M.labels (W.site n) θ; let g := freeIntegrand M.trace M.labels offset θ
  have conv (y : ℝ) (yp : 0<y) : Tendsto (fun n=>f n y) atTop (𝓝 (g y)) := by
    have d := fixed_height W h0 hπ (fun _=>M) yp
    change Tendsto (fun n=>g y-f n y) atTop (𝓝 0) at d
    have l := (tendsto_const_nhds (x:=g y)).sub d
    simpa only [sub_zero,sub_sub_cancel] using l
  have meas (n) : AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)) := by
    let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩; exact (finite_integrable M.trace M.labels _ (W.disjoint n) M.pos M.cyc M.herm M.normalized θ).aestronglyMeasurable
  have gb (y) (yp : 0<y) : |g y|≤wallMajor K y := by
    apply le_of_tendsto (conv y yp).abs (Eventually.of_forall (fun n=>?_))
    let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩; exact (finite_integrand_spec M.trace M.labels _ (W.disjoint n) M.pos M.cyc M.herm M.normalized θ yp).2
  refine ⟨?_,gb⟩; have mg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := aestronglyMeasurable_of_tendsto_ae atTop meas (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp; exact conv y yp)
  apply (((Potential.scalar_integral 4).1.const_mul 2).const_mul (Fintype.card K:ℝ)).mono' mg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp; exact gb y yp

/-- First limit for each of the three folded integrals: a *varying*
tracial model is used on the two sides of the comparison at index `n`. -/
theorem walls_to_free (M : ℕ→WallTest I) :
    Tendsto (fun n=>(∫ y in Ioi 0,finiteIntegrand (M n).trace (M n).labels (W.site n) θ y)-(∫ y in Ioi 0,freeIntegrand (M n).trace (M n).labels offset θ y)) atTop (𝓝 0) := by
  let f := fun n=>finiteIntegrand (M n).trace (M n).labels (W.site n) θ; let g := fun n=>freeIntegrand (M n).trace (M n).labels offset θ
  have fi (n) : IntegrableOn (f n) (Ioi 0) := by let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩; exact finite_integrable (M n).trace (M n).labels _ (W.disjoint n) (M n).pos (M n).cyc (M n).herm (M n).normalized θ
  have control := fun n=>free_control W h0 hπ (M n)
  have lim := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=fun n y=>f n y-g n y) (f:=fun _=>0) (fun y=>2*wallMajor K y)
    (fun n=>(fi n).aestronglyMeasurable.sub (control n).1.aestronglyMeasurable) ((((Potential.scalar_integral 4).1.const_mul 2).const_mul (Fintype.card K:ℝ)).const_mul 2) (fun n=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp; let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩
      have a := (finite_integrand_spec (M n).trace (M n).labels _ (W.disjoint n) (M n).pos (M n).cyc (M n).herm (M n).normalized θ (mem_Ioi.mp yp)).2
      have b := (control n).2 y yp; change |f n y|≤wallMajor K y at a; change |g n y|≤wallMajor K y at b
      exact (abs_sub _ _).trans (by linarith only [a,b])) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp; simpa only [neg_sub,neg_zero] using (fixed_height W h0 hπ M (mem_Ioi.mp yp)).neg)
  simp only [integral_zero] at lim; apply lim.congr; intro n; exact integral_sub (fi n) (control n).1

end SynchronousBinary.Six.Path.BlockTrace
