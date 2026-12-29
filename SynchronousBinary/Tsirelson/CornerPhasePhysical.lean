import SynchronousBinary.Tsirelson.CornerPhaseEstimates

/-! §12.3. Lower comparison for an actual finite near-minimizer,
after applying physical stability at its multiplicity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Lift.CornerParameters
open MatrixAnalysis Rigid Rigid.LinearRepair Blocks Threshold Filter Topology
open GlobalCritical TracialUltrapower
open Phys (V response amp riesz bilinearLift)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {n k : ℕ} {z κ β U μ δ L ξ C η b err c : ℝ} {s l : Site n → ℝ}

/-- The same baseline works for every auxiliary dimension k. -/
theorem lower_physical (h : CornerParameters z κ β U μ δ s l L ξ)
    (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hb : Radii C η b) (ht : κ*δ < b) (hg : 2*|κ| < b)
    (herr : combinedError l C L κ δ ξ η ≤ err)
    (H : V (2*n+1) →L[ℝ] V (2*n+1)) (g : Site n → V (2*n+1))
    (R : Fin 4 → Rigid.Mat n) (hr : ∀ i, IsStarProjection (R i))
    (hc : 0 < c) (hC : velocityConstant c ≤ C)
    (hctrl : Controlled n (curvedData z α r ε κ β U μ δ) R (2*|κ|))
    (hst : Stable n (curvedData z α r ε κ β U μ δ) R c)
    (hk : 0 < k)
    {F : Site n → Site n → CMatrix ((2*n+1)*k)} (hf : Rigid.MatrixUnits F)
    (p : CMatrix ((2*n+1)*k) ≃⋆ₐ[ℂ] Lift.Mat (CMatrix k) (2*n+1))
    (hdec : ∀ x, ((2*n+1:ℕ):ℝ) * (matrixTrace _ x).re = ∑ i, (matrixTrace k (p x i i)).re)
    (he : p (∑ i, ampHom hf (R i)) = Matrix.diagonal (fun i => s i • (1:CMatrix k)))
    (hw : ∀ Q : Site n → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      TrialEstimate (matrixTrace k) (matrixTrace _) p H g Q (curvedData z α r ε κ β U μ δ)
        (fun i => ampHom hf (R i)) C (κ*δ) η)
    (P : Fin 4 → CMatrix ((2*n+1)*k)) (hp : Projections P) :
    let q := curvedObjective α r ε κ β U μ δ h.hk h.hd.1
    q.finite P ≤ q.finite (fun i => physicalMatrix (R i)) + (κ*δ)^2 →
      ∃ Q : Site n → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
        LowerEstimate H g (matrixTrace k) Q l
          (((2*n+1:ℕ):ℝ) * (q.finite P - q.finite (fun i => physicalMatrix (R i))) / (κ*δ)^2) err := by
  intro q hnear
  let m := (2*n+1)*k
  have hm : 0 < m := by unfold m;positivity
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let τ := matrixTrace m
  have hτ : τ 1 = 1 := by unfold τ; rw [matrixTrace_eq,normalizedTrace_one]
  have cyc : ∀ x y, τ (x*y) = τ (y*x) := by
    intro x y
    unfold τ
    rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  let D := curvedData z α r ε κ β U μ δ
  let f := clippedWave U μ β κ δ
  let R' := fun i => ampHom hf (R i)
  have hD : D.Control R' (2*|κ|) := hctrl _ F hf
  have hb' (Z : Fin 4 → CMatrix m) (hZ : Projections Z) :
      |q.finite Z - (D.energy τ Z + (τ (cfc f (∑ i, Z i))).re +
        curvedConstant z κ β U μ δ)| ≤ (κ*δ)^2 := by
    apply (curved_bridge τ cyc hτ α r ε h.hz h.hu h.hm h.hb h.hk h.hd Z hZ).trans
    have hu := mul_le_of_le_one_left (sq_nonneg (κ*δ)) h.hk'
    linarith only [h.error_le,hu,sq_nonneg (κ*δ)]
  have ht' := mul_pos h.hk h.hd.1
  obtain ⟨T,hT,hq,hdist⟩ := stable_velocity hk q R hr hc ht' hst hD.cf f
    (clippedWave_lipschitz h.hm h.hb h.hk h.hd) hb' hf P hp hnear
  have hmin (Z : Fin 4 → CMatrix m) (hZ : Projections Z) : D.energy τ R' ≤ D.energy τ Z := by
    have hnonneg : 0 ≤ orbitSq τ Z R' := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨u,rfl⟩
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact sub_nonneg.mp ((mul_nonneg hc.le hnonneg).trans
      (hst _ τ (repairable_matrix m) F hf Z hZ))
  have hv (i) : two τ (T i-R' i) ≤ C*(κ*δ) := by
    apply le_trans _ (hdist.trans (mul_le_mul_of_nonneg_right hC ht'.le))
    exact Finset.single_le_sum (f := fun j => two τ (T j-R' j))
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hl := h.lower α r ε hη hb ht hg herr (by positivity) τ p hdec cyc hτ H g R' hD
    he hw hmin T hT hv
  change ∃ Q : Site n → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
    LowerEstimate H g (matrixTrace k) Q l
      (((2*n+1:ℕ):ℝ) * (q.finite T - Threshold.thresholdScore τ q.C q.b q.a q.y R') / (κ*δ)^2)
        err at hl
  rwa [hq,physical_threshold τ cyc hτ hf q R hr] at hl

end SynchronousBinary.Tsirelson.Response.Lift.CornerParameters
