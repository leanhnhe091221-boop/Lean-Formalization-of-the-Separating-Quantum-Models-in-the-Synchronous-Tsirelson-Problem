import SynchronousBinary.Tsirelson.ContrastSection

/-! Joint analyticity of the perturbing score and its physical derivatives
when the six coefficients vary. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem joint_deriv {P W Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (f : P → W → Z) (c : P) (x : W)
    (ha : AnalyticAt ℝ (fun z : P × W => f z.1 z.2) (c,x)) :
    AnalyticAt ℝ (fun z : P × W => fderiv ℝ (f z.1) z.2) (c,x) := by
  let F := fun z : P × W => f z.1 z.2
  let J := ContinuousLinearMap.inr ℝ P W
  let T := (ContinuousLinearMap.compL ℝ W (P × W) Z).flip J
  have h : AnalyticAt ℝ (fun z => T (fderiv ℝ F z)) (c,x) :=
    (T.analyticAt _).comp ha.fderiv
  apply h.congr
  filter_upwards [ha.eventually_analyticAt] with z hz
  have hd : HasFDerivAt (fun w => (z.1,w)) J z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  have he : HasFDerivAt (f z.1) (T (fderiv ℝ F z)) z.2 :=
    (show HasFDerivAt F (fderiv ℝ F z) (z.1,z.2) from hz.hasStrictFDerivAt.hasFDerivAt).comp z.2 hd
  exact he.fderiv.symm

variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.joint_score (h : Section n L) (c : Edges) :
    AnalyticAt ℝ (fun z : Edges × V (2*n+1) => score z.1 L z.2) (c,0) := by
  have hl (i : Fin 4) :
      AnalyticAt ℝ (fun z : Edges × V (2*n+1) => L i z.2) (c,0) :=
    (h.ha i).comp (f := Prod.snd) ((ContinuousLinearMap.snd ℝ Edges (V (2*n+1))).analyticAt (c,0))
  have ht (i j : Fin 4) : AnalyticAt ℝ (fun z : Edges × V (2*n+1) =>
      z.1 i j * trace (L i z.2 * L j z.2)) (c,0) := by
    let ev : Edges →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i)
    exact ((ev.comp (ContinuousLinearMap.fst ℝ Edges (V (2*n+1)))).analyticAt (c,0)).mul
      (AnalyticAt.comp (g := (traceLinearMap (Fin (2*n+1)) ℝ ℝ).toContinuousLinearMap)
        (f := fun z : Edges × V (2*n+1) => L i z.2 * L j z.2)
        (ContinuousLinearMap.analyticAt _ _) ((hl i).mul (hl j)))
  exact (((((ht 0 1).add (ht 0 2)).add (ht 0 3)).add (ht 1 2)).add (ht 1 3)).add (ht 2 3)

theorem Section.joint_grad (h : Section n L) (c : Edges) :
    AnalyticAt ℝ (fun z : Edges × V (2*n+1) => grad (score z.1 L) z.2) (c,0) :=
  AnalyticAt.comp (g := (dual (2*n+1)).symm.toContinuousLinearMap) (ContinuousLinearMap.analyticAt _ _)
    (joint_deriv (fun c => score c L) c 0 (h.joint_score c))

theorem Section.joint_hess (h : Section n L) (c : Edges) :
    AnalyticAt ℝ (fun z : Edges × V (2*n+1) => hess (score z.1 L) z.2) (c,0) :=
  joint_deriv (fun c => grad (score c L)) c 0 (h.joint_grad c)

end SynchronousBinary.Tsirelson.Response.Phys

