import SynchronousBinary.Tsirelson.EmbeddingEigen

/-! §§12.2–3. Rotate amplified coordinates to the eigenbasis of
the moving physical anchor. Reading the diagonal of a rotated velocity
is exactly pairing its original matrix with the rank-one probe. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair Restricted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {n d k : ℕ}


open Band (Family OrthoRows Eig)
open Phys (eigVec)
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def originalMatrix (k : ℕ) (v : Family d) (hv : OrthoRows v) :
    CMatrix (d*k) ≃⋆ₐ[ℂ] Mat (CMatrix k) d :=
  (matrixCoordinates d k).trans (rotateCoordinates (CMatrix k) v hv).symm

theorem originalMatrix_rotate (v : Family d) (hv : OrthoRows v) (X : CMatrix (d*k)) :
    rotateCoordinates (CMatrix k) v hv (originalMatrix k v hv X) = matrixCoordinates d k X := by
  exact StarAlgEquiv.apply_symm_apply _ _

theorem originalMatrix_diag (v : Family d) (hv : OrthoRows v) (X : CMatrix (d*k))
    (i : Fin d) :
    Blocks.block X i = read (probe (eigVec v hv) i) (originalMatrix k v hv X) := by
  rw [← rotateCoordinates_diag,originalMatrix_rotate,matrixCoordinates_diag]

theorem originalMatrix_trace (hd : 0 < d) (v : Family d) (hv : OrthoRows v) (X : CMatrix (d*k)) :
    (d:ℝ) * (matrixTrace _ X).re =
      ∑ i, (matrixTrace _ (originalMatrix k v hv X i i)).re := by
  refine (rotateCoordinates_trace (matrixTrace k) (matrixTrace (d*k)) (originalMatrix k v hv)
    v hv).mpr ?_ X
  intro Y
  simpa only [originalMatrix_rotate] using matrixCoordinates_trace hd Y

theorem matrixCoordinates_anchor (d k : ℕ) (s : Fin d → ℝ) :
    matrixCoordinates d k (Blocks.anchor k s) =
      Matrix.diagonal (fun i => s i • (1 : CMatrix k)) := by
  rw [Blocks.anchor_eq]
  let D := Matrix.diagonal (fun i => s i • (1 : CMatrix k))
  change CStarMatrix.ofMatrixStarAlgEquiv.symm
    ((matrixBlockFlatten d k).symm (matrixBlockFlatten d k (CStarMatrix.ofMatrixStarAlgEquiv D))) = D
  rw [StarAlgEquiv.symm_apply_apply,StarAlgEquiv.symm_apply_apply]

theorem originalMatrix_anchor (k : ℕ) (v : Family d) (hv : OrthoRows v)
    (M : Band.Mat d) (s : Fin d → ℝ) (he : ∀ i, Eig M (s i) (v i)) :
    originalMatrix k v hv (Blocks.anchor k s) = tensor M (1 : CMatrix k) := by
  apply (rotateCoordinates (CMatrix k) v hv).injective
  exact (originalMatrix_rotate v hv _).trans ((matrixCoordinates_anchor d k s).trans
    (rotateCoordinates_anchor v hv M s he).symm)

def eigenAmp (X : Space.{0}) (hd : 0 < d) (v : Family d) (hv : OrthoRows v) :
    (X.amp d hd).Alg ≃⋆ₐ[ℂ] Mat X.Alg d :=
  (ampCoordinates X d hd).trans (rotateCoordinates X.Alg v hv)

theorem eigenAmp_diag (X : Space.{0}) (hd : 0 < d) (v : Family d) (hv : OrthoRows v)
    (Y : (X.amp d hd).Alg) (i : Fin d) :
    eigenAmp X hd v hv Y i i = read (probe (eigVec v hv) i) (ampCoordinates X d hd Y) :=
  rotateCoordinates_diag v hv _ i

theorem eigenAmp_trace (X : Space.{0}) (hd : 0 < d) (v : Family d) (hv : OrthoRows v)
    (Y : (X.amp d hd).Alg) :
    (d:ℝ) * ((X.amp d hd).tr Y).re =
      ∑ i, (X.tr (eigenAmp X hd v hv Y i i)).re :=
  (rotateCoordinates_trace X.tr (X.amp d hd).tr (ampCoordinates X d hd) v hv).mp
    (ampCoordinates_trace X d hd) Y

theorem eigenAmp_anchor (X : Space.{0}) (hd : 0 < d) (v : Family d) (hv : OrthoRows v)
    (M : Band.Mat d) (s : Fin d → ℝ) (he : ∀ i, Eig M (s i) (v i))
    (Y : (X.amp d hd).Alg) (hY : ampCoordinates X d hd Y = tensor M 1) :
    eigenAmp X hd v hv Y = Matrix.diagonal (fun i => s i • (1 : X.Alg)) := by
  rw [eigenAmp,StarAlgEquiv.trans_apply,hY,rotateCoordinates_anchor v hv M s he]

end SynchronousBinary.Tsirelson.Response.Lift
