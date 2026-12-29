import SynchronousBinary.ProjectionCornerMatrices
import SynchronousBinary.AmplifiedTracialPairing
import SynchronousBinary.MatrixAmplification

/-! Five-projection reflection from the proof at the end of §6. The block
identities specialize the algebraic calculation of UnbalancedFaceReflection.
Here the new space is an actual nonzero matrix space: compress the pieces
to an orthonormal frame of the kernel, then take their complements. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Binary
open MatrixAnalysis Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

structure FiveFrame (a : ℝ) (d : ℕ) where
  size : 0 < d
  P : Fin 5 → CMatrix d
  proj : ∀ i, IsStarProjection (P i)
  total : ∑ i, P i = (a : ℂ) • 1

namespace FiveFrame
variable {a : ℝ} {d : ℕ} (r : FiveFrame a d)

abbrev Mat (d : ℕ) := Matrix (Fin 5) (Fin 5) (CMatrix d)

def blockGram : Mat d := Matrix.of fun i j => r.P i * r.P j

def kernel : Mat d := diagonal r.P - (a : ℂ)⁻¹ • r.blockGram

theorem blockGram_sq : r.blockGram * r.blockGram = (a : ℂ) • r.blockGram := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, blockGram, Matrix.of_apply, Matrix.smul_apply]
  calc
    _ = ∑ k, r.P i * (r.P k * r.P k) * r.P j := by simp only [mul_assoc]
    _ = _ := by
      simp only [fun k => (r.proj k).isIdempotentElem.eq, ← Finset.sum_mul, ← Finset.mul_sum,
        r.total, mul_smul_comm, mul_one, smul_mul_assoc]

theorem kernel_diag (i : Fin 5) :
    r.kernel i i = (1 - (a : ℂ)⁻¹) • r.P i := by
  simp [kernel,blockGram,(r.proj i).isIdempotentElem.eq,sub_smul]

theorem kernel_right : r.kernel * diagonal r.P = r.kernel := by
  have he : r.blockGram * diagonal r.P = r.blockGram := by
    apply Matrix.ext; intro i j
    simp [blockGram, Matrix.mul_diagonal, mul_assoc, (r.proj j).isIdempotentElem.eq]
  simp only [kernel, sub_mul, smul_mul_assoc, he, Matrix.diagonal_mul_diagonal,
    fun i => (r.proj i).isIdempotentElem.eq]

theorem kernel_proj (ha : 1 < a) : IsStarProjection r.kernel := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have he : diagonal r.P * r.blockGram = r.blockGram := by
    apply Matrix.ext; intro i j
    simp [blockGram,Matrix.diagonal_mul, ← mul_assoc, (r.proj i).isIdempotentElem.eq]
  have hz : r.kernel * r.blockGram = 0 := by
    rw [kernel, sub_mul, he, smul_mul_assoc, blockGram_sq, smul_smul, inv_mul_cancel₀ ha',
      one_smul, sub_self]
  constructor
  · change r.kernel * r.kernel = r.kernel
    conv_lhs => rhs; rw [kernel]
    rw [mul_sub, kernel_right, mul_smul_comm, hz, smul_zero, sub_zero]
  · have hs : star r.blockGram = r.blockGram := by
      apply Matrix.ext; intro i j
      simp [blockGram,star_mul,
        fun k => (r.proj k).isSelfAdjoint.star_eq]
    change star r.kernel = r.kernel
    rw [kernel, star_sub, star_smul, hs, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      fun k => (r.proj k).isSelfAdjoint.star_eq]

def piece (i : Fin 5) : Mat d :=
  (a / (a-1) : ℂ) • (r.kernel * Matrix.single i i 1 * r.kernel)

theorem factor_eq (ha : 1 < a) :
    (a / (a-1) : ℂ) * (1-(a : ℂ)⁻¹) = 1 := by
  have hz : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have h1 : (a : ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr ha).ne'
  field_simp

theorem piece_proj (ha : 1 < a) (i : Fin 5) : IsStarProjection (r.piece i) := by
  let E : Mat d := Matrix.single i i 1
  let Q := r.kernel
  let b : ℂ := 1 - (a : ℂ)⁻¹
  have hQ : Q * Q = Q := (r.kernel_proj ha).isIdempotentElem.eq
  have hc : E * Q * E = b • (diagonal r.P * E) := by
    have hd : diagonal r.P * E = Matrix.single i i (r.P i) := by
      apply Matrix.ext; intro j k
      by_cases hi : i = j
      · subst j
        by_cases hj : i = k <;> simp [E, Matrix.diagonal_mul, Matrix.single, hj]
      · simp [E, Matrix.diagonal_mul, Matrix.single, hi]
    rw [hd]
    change Matrix.single i i 1 * r.kernel * Matrix.single i i 1 = _
    rw [Matrix.single_mul_mul_single, one_mul, mul_one, kernel_diag]
    apply Matrix.ext; intro j k
    simp [b,Matrix.single,smul_ite]
  have hs : Q * E * Q * (Q * E * Q) = b • (Q * E * Q) := by
    calc
      _ = Q * E * (Q * Q) * E * Q := by simp only [mul_assoc]
      _ = Q * (E * Q * E) * Q := by rw [hQ]; simp only [mul_assoc]
      _ = _ := by rw [hc, mul_smul_comm, ← mul_assoc Q, r.kernel_right, smul_mul_assoc]
  constructor
  · change r.piece i * r.piece i = r.piece i
    dsimp only [piece]
    rw [smul_mul_assoc, mul_smul_comm, hs, smul_smul _ b, show (a / (a-1) : ℂ)*b = 1 from
      factor_eq ha, one_smul]
  · change star (r.piece i) = r.piece i
    rw [piece,star_smul,star_mul,star_mul,(r.kernel_proj ha).isSelfAdjoint.star_eq]
    simp [Matrix.star_eq_conjTranspose, mul_assoc]


theorem piece_total (ha : 1 < a) :
    (∑ i, r.piece i) = (a / (a-1) : ℂ) • r.kernel := by
  simp only [piece, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    coordinate_projection_sum, mul_one, (r.kernel_proj ha).isIdempotentElem.eq]


theorem kernel_ne (ha : 1 < a) : r.kernel ≠ 0 := by
  have h : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have e : ∑ i, r.kernel i i = ((a:ℂ) - 1) • (1 : CMatrix d) := by
    simp only [kernel_diag, ← Finset.smul_sum, r.total, smul_smul, sub_mul, one_mul,
      inv_mul_cancel₀ h]
  let : NeZero d := ⟨r.size.ne'⟩
  intro hz
  rw [hz] at e
  have h1 : (a:ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr ha).ne'
  simp at e
  have eq := congrArg (fun T : CMatrix d => T 0 0) e
  exact h1 (by simpa using eq.symm)

theorem piece_support (ha : 1 < a) (i : Fin 5) : r.piece i * r.kernel = r.piece i := by
  rw [piece, smul_mul_assoc, mul_assoc, (r.kernel_proj ha).isIdempotentElem.eq]

def next (x : ℝ) := 5 - x / (x-1)

include r in
theorem step (ha : 1 < a) : ∃ e, Nonempty (FiveFrame (next a) e) := by
  let f : Mat d ≃⋆ₐ[ℂ] CMatrix (5*d) :=
    CStarMatrix.ofMatrixStarAlgEquiv.trans (matrixBlockFlatten 5 d)
  have hR := (r.kernel_proj ha).map f.toStarAlgHom
  obtain ⟨e,he,G,hi,hf,_⟩ := exists_projection_frame hR (show f r.kernel ≠ 0 from
    fun hz => r.kernel_ne ha (f.injective (hz.trans (map_zero f).symm)))
  let q i := Gᴴ * f (r.piece i) * G
  have hq (i) : IsStarProjection (q i) := by
    refine frame_compression_projection G hf ((r.piece_proj ha i).map f.toStarAlgHom) ?_
    change f (r.piece i) * f r.kernel = _
    rw [← map_mul,r.piece_support ha]
  have hsum : ∑ i, q i = (a/(a-1) : ℂ) • (1 : CMatrix e) := by
    have h : G*Gᴴ = f r.kernel := hf
    simp only [q,← Matrix.sum_mul,← Matrix.mul_sum,← map_sum,r.piece_total ha,map_smul,
      Matrix.mul_smul,Matrix.smul_mul,← h,← Matrix.mul_assoc,hi,Matrix.one_mul]
  refine ⟨e,⟨⟨he,fun i => 1-q i,fun i => (hq i).one_sub,?_⟩⟩⟩
  rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,next]
  push_cast
  rw [sub_smul]

end FiveFrame
end SynchronousBinary.Tsirelson.Binary
