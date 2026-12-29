import SynchronousBinary.Tsirelson.EmbeddingFrame
import SynchronousBinary.Tsirelson.CornerPhasePhysical

/-! §12.3. Actual comparison from physical control, separated corners,
and the amplified Taylor pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair GlobalCritical Restricted
open Phys (V response eigVec)
open Band (Family OrthoRows Eig)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
variable {n : ℕ} {z κ β U μ δ L ξ C η b c a err : ℝ}
    {s l : Fin (2*n+1) → ℝ}

theorem estimates (X : Space.{0}) (hd : 0 < 2*n+1) (Q : Fin (2*n+1) → X.Alg)
    (hq : ∀ i, IsStarProjection (Q i))
    (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ)
    (h : CornerParameters z κ β U μ δ s l L ξ)
    (_hC : 1 ≤ C) (hη : 0 < η) (hη' : η ≤ 1) (hγ : 2*|κ| < b) (ht : κ*δ < b)
    (hradii : Radii C η b)
    (R : Fin 4 → Rigid.Mat n) (hr : ∀ i, IsStarProjection (R i))
    (v : Family (2*n+1)) (hv : OrthoRows v) (he : ∀ i, Eig (∑ j, R j) (s i) (v i))
    (H : V (2*n+1) →L[ℝ] V (2*n+1)) (hH : IsUnit H)
    (target : Data (2*n+1)) (hclose : dist (response H (eigVec v hv)) target ≤ err)
    (hc : 0 < c) (hvc : velocityConstant c ≤ C)
    (hst : Stable n (curvedData z α r ε κ β U μ δ) R c)
    (hctrl : Controlled n (curvedData z α r ε κ β U μ δ) R (2*|κ|))
    (ha : ∀ x ∈ SmoothTrace.Interval, |(curvedData z α r ε κ β U μ δ).g x| ≤ a)
    (htr : Trials H (eigVec v hv) (curvedData z α r ε κ β U μ δ) R C (κ*δ) η a)
    (herr : combinedError l C L κ δ ξ η ≤ err) :
    Nonempty (Estimates X hd Q l target (curvedObjective α r ε κ β U μ δ h.hk h.hd.1)
      (κ*δ) err) := by
  let Y := X.amp (2*n+1) hd
  let q := ampCoordinates X (2*n+1) hd
  let p := eigenAmp X hd v hv
  let g := eigVec v hv
  let F := frame_units q
  let R' := fun i => ampHom F (R i)
  let obj := curvedObjective α r ε κ β U μ δ h.hk h.hd.1
  let R₀ := fun i => physicalMatrix (R i)
  obtain ⟨he',hw'⟩ := htr.on_frame hr he ha X.tr Y.tr q p X.one Y.one X.cyc Y.cyc
    (ampCoordinates_trace X _ hd) (fun _ => rfl)
  obtain ⟨P,hP,hcost⟩ := h.upper α r ε ⟨hη,hη'⟩ hradii ht hγ herr hd
    X.tr Y.tr p (eigenAmp_trace X hd v hv) X.one X.cyc Y.cyc Y.one H g Q hq
    R' (hctrl Y.Alg _ F) he' (hw' Q hq)
  change UpperEstimate H g X.tr Q l
    (((2*n+1:ℕ):ℝ) * (score Y.tr obj P - score Y.tr obj R') / (κ*δ)^2) err at hcost
  have hbase : score Y.tr obj R' = obj.finite R₀ := physical_threshold Y.tr Y.cyc Y.one F obj R hr
  rw [hbase] at hcost
  refine ⟨⟨H,g,hH,Phys.eigVec_sum hd v hv,hclose,R₀,fun i => (hr i).map physicalMatrix,P,hP,
    obj.finite R₀,(κ*δ)^2,sq_pos_of_pos (mul_pos h.hk h.hd.1),hcost,?_⟩⟩
  intro k hk T hT hnear
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero ((2*n+1)*k) := ⟨by positivity⟩
  have one (m : ℕ) [NeZero m] : matrixTrace m 1 = 1 := by
    rw [matrixTrace_eq,normalizedTrace_one]
  have cyc (m : ℕ) (x y : CMatrix m) : matrixTrace m (x*y) = matrixTrace m (y*x) := by
    rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  obtain ⟨hs,hw⟩ := htr.on_frame hr he ha (matrixTrace k) (matrixTrace ((2*n+1)*k))
    (originalMatrix k v hv) (matrixCoordinates (2*n+1) k)
    (one _) (one _) (cyc _) (cyc _) (originalMatrix_trace hd v hv) (originalMatrix_rotate v hv)
  exact h.lower_physical α r ε ⟨hη,hη'⟩ hradii ht hγ herr H g R hr hc hvc hctrl hst hk
    (frame_units (originalMatrix k v hv)) (matrixCoordinates (2*n+1) k)
    (matrixCoordinates_trace hd) hs hw T hT hnear

end SynchronousBinary.Tsirelson.Response.Lift
