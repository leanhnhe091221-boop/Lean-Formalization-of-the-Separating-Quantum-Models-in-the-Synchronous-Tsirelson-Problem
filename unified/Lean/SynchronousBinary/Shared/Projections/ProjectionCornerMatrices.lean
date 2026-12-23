import SynchronousBinary.Matrix.Projections.MatrixProjectionFrames
import SynchronousBinary.Shared.Projections.ProjectionCompressionRounding
import SynchronousBinary.Definitions.Tables

/-! True matrix models on the nonzero range of a projection, with its normalized trace. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem exists_projection_frame {d : ℕ} {E : CMatrix d} (hE : IsStarProjection E) (hne : E ≠ 0) :
    ∃ r : ℕ, 0<r ∧ ∃ G : Matrix (Fin d) (Fin r) ℂ,
      Gᴴ*G=1 ∧ G*Gᴴ=E ∧ E.trace=(r:ℂ) := by
  classical
  let α := {i // hE.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  let F := matrixProjectionFrame hE
  have hFi : Fᴴ*F=1 := matrixProjectionFrame_initial hE
  have hFf : F*Fᴴ=E := matrixProjectionFrame_final hE
  have hcard : 0<Fintype.card α := by
    by_contra hn
    haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    apply hne
    rw [← hFf]
    ext i j
    simp [Matrix.mul_apply]
  let e := (Fintype.equivFin α).symm
  let G := F.submatrix id e
  have hGi : Gᴴ*G=1 := by
    dsimp only [G]
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,hFi,Matrix.submatrix_one_equiv]
  have hGf : G*Gᴴ=E := by
    dsimp only [G]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hFf,Matrix.submatrix_id_id]
  refine ⟨Fintype.card α,hcard,G,hGi,hGf,?_⟩
  calc
    E.trace=(G*Gᴴ).trace := congrArg Matrix.trace hGf.symm
    _=(Fintype.card α:ℂ) := by rw [Matrix.trace_mul_comm,hGi,Matrix.trace_one,Fintype.card_fin]

lemma frame_compression_product {d r : ℕ} {E : CMatrix d}
    (G : Matrix (Fin d) (Fin r) ℂ) (hG : G*Gᴴ=E)
    (P Q : CMatrix d) (hP : P*E=P) :
    (Gᴴ*P*G)*(Gᴴ*Q*G)=Gᴴ*(P*Q)*G := by
  calc
    _ = Gᴴ*(P*(G*Gᴴ))*Q*G := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hG,hP]; simp only [Matrix.mul_assoc]

lemma frame_compression_projection {d r : ℕ} {E P : CMatrix d}
    (G : Matrix (Fin d) (Fin r) ℂ) (hG : G*Gᴴ=E)
    (hP : IsStarProjection P) (hPE : P*E=P) : IsStarProjection (Gᴴ*P*G) := by
  constructor
  · change (Gᴴ*P*G)*(Gᴴ*P*G)=Gᴴ*P*G
    rw [frame_compression_product G hG P P hPE,hP.isIdempotentElem.eq]
  · change (Gᴴ*P*G)ᴴ=Gᴴ*P*G
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hP.isSelfAdjoint.isHermitian.eq,Matrix.mul_assoc]

lemma frame_compression_trace {d r : ℕ} {E : CMatrix d}
    (G : Matrix (Fin d) (Fin r) ℂ) (hG : G*Gᴴ=E)
    (P : CMatrix d) (hP : P*E=P) : (Gᴴ*P*G).trace=P.trace := by
  rw [Matrix.trace_mul_comm (Gᴴ*P),← Matrix.mul_assoc,hG,Matrix.trace_mul_comm,hP]

theorem corner_projection_moments_realizable {d : ℕ} {I : Type*}
    (E : CMatrix d) (hE : IsStarProjection E) (hne : E ≠ 0)
    (P : I → CMatrix d) (hP : ∀ i, IsStarProjection (P i)) (hle : ∀ i, P i ≤ E) :
    SynchronousBinary.MatrixRealizable (fun i j => (P i*P j).trace.re/E.trace.re) := by
  obtain ⟨r,hr,G,hGi,hGf,htr⟩ := exists_projection_frame hE hne
  have hPE (i : I) : P i*E=P i := ((hP i).le_iff_mul_eq_left hE).mp (hle i)
  let Q (i : I) := Gᴴ*P i*G
  refine ⟨r,hr,Q,?_,?_⟩
  · intro i
    have h := frame_compression_projection G hGf (hP i) (hPE i)
    exact ⟨h.isIdempotentElem.eq,h.isSelfAdjoint.isHermitian.eq⟩
  · funext i j
    have ht : (Q i*Q j).trace=(P i*P j).trace := by
      dsimp only [Q]
      rw [frame_compression_product G hGf (P i) (P j) (hPE i)]
      exact frame_compression_trace G hGf (P i*P j) (by rw [Matrix.mul_assoc,hPE j])
    simp only [SynchronousBinary.matrixMoments,ht,htr,Complex.natCast_re]

end SynchronousBinary.MatrixAnalysis
