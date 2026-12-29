import SynchronousBinary.Tsirelson.UnbalancedFaceModel

/-! Section 3.6. The reflection λ ↦ λ/(λ−1) in the corner of
diag(Pᵢ) − λ⁻¹[PᵢPⱼ]. Keeping zero directions in the ambient matrix
allows this construction without any basis or dimension restrictions. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarQuad
open ProjectionCorner Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {a : ℝ} {t : Fin 4 → ℝ} (r : ScalarQuad a t)

abbrev Mat := Matrix (Fin 4) (Fin 4) r.A

def amp : r.Mat →ₗ[ℂ] ℂ := r.τ.comp (Matrix.traceLinearMap (Fin 4) ℂ r.A)

theorem amp_apply (X : r.Mat) : r.amp X = ∑ i, r.τ (X i i) := by
  change r.τ (∑ i, X i i) = _
  rw [map_sum]

theorem amp_cyclic (X Y : r.Mat) : r.amp (X*Y) = r.amp (Y*X) := by
  rw [amp_apply, amp_apply]
  exact amplified_trace_cyclic r.τ.toAddMonoidHom r.cyclic X Y

theorem amp_adj (X : r.Mat) : r.amp (star X) = star (r.amp X) := by
  simp [amp_apply, Matrix.star_eq_conjTranspose, star_sum, r.adj]

theorem amp_positive (X : r.Mat) : 0 ≤ (r.amp (star X*X)).re := by
  simp only [amp_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => r.positive _

def blockGram : r.Mat := Matrix.of fun i j => r.P i * r.P j

def kernel : r.Mat := diagonal r.P - (a : ℂ)⁻¹ • r.blockGram

theorem blockGram_sq : r.blockGram * r.blockGram = (a : ℂ) • r.blockGram := by
  ext i j
  simp only [Matrix.mul_apply, blockGram, Matrix.of_apply, Matrix.smul_apply]
  calc
    _ = ∑ k, r.P i * (r.P k * r.P k) * r.P j := by simp only [mul_assoc]
    _ = _ := by
      simp only [fun k => (r.proj k).isIdempotentElem.eq, ← Finset.sum_mul, ← Finset.mul_sum,
        r.total, mul_smul_comm, mul_one, smul_mul_assoc]

theorem kernel_diag (i : Fin 4) :
    r.kernel i i = (1 - (a : ℂ)⁻¹) • r.P i := by
  simp [kernel,blockGram,(r.proj i).isIdempotentElem.eq,sub_smul]

theorem kernel_right : r.kernel * diagonal r.P = r.kernel := by
  have he : r.blockGram * diagonal r.P = r.blockGram := by
    ext i j
    simp [blockGram, Matrix.mul_diagonal, mul_assoc, (r.proj j).isIdempotentElem.eq]
  simp only [kernel, sub_mul, smul_mul_assoc, he, Matrix.diagonal_mul_diagonal,
    fun i => (r.proj i).isIdempotentElem.eq]

theorem kernel_proj (ha : 1 < a) : IsStarProjection r.kernel := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have he : diagonal r.P * r.blockGram = r.blockGram := by
    ext i j
    simp [blockGram,Matrix.diagonal_mul, ← mul_assoc, (r.proj i).isIdempotentElem.eq]
  have hz : r.kernel * r.blockGram = 0 := by
    rw [kernel, sub_mul, he, smul_mul_assoc, blockGram_sq, smul_smul, inv_mul_cancel₀ ha',
      one_smul, sub_self]
  constructor
  · change r.kernel * r.kernel = r.kernel
    conv_lhs => rhs; rw [kernel]
    rw [mul_sub, kernel_right, mul_smul_comm, hz, smul_zero, sub_zero]
  · have hs : star r.blockGram = r.blockGram := by
      ext i j
      simp [blockGram,star_mul,
        fun k => (r.proj k).isSelfAdjoint.star_eq]
    change star r.kernel = r.kernel
    rw [kernel, star_sub, star_smul, hs, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      fun k => (r.proj k).isSelfAdjoint.star_eq]

theorem kernel_trace (ha : 1 < a) : r.amp r.kernel = (a : ℂ)-1 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  rw [amp_apply]
  simp only [r.kernel_diag, map_smul]
  rw [← Finset.smul_sum, ← map_sum, r.total, map_smul, r.unit, smul_eq_mul, smul_eq_mul, mul_one, sub_mul, one_mul, inv_mul_cancel₀ ha']

def piece (i : Fin 4) : r.Mat :=
  (a / (a-1) : ℂ) • (r.kernel * Matrix.single i i 1 * r.kernel)

theorem factor_eq (ha : 1 < a) :
    (a / (a-1) : ℂ) * (1-(a : ℂ)⁻¹) = 1 := by
  have hz : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have h1 : (a : ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr ha).ne'
  field_simp

theorem piece_proj (ha : 1 < a) (i : Fin 4) : IsStarProjection (r.piece i) := by
  let E : r.Mat := Matrix.single i i 1
  let Q := r.kernel
  let b : ℂ := 1 - (a : ℂ)⁻¹
  have hQ : Q * Q = Q := (r.kernel_proj ha).isIdempotentElem.eq
  have hc : E * Q * E = b • (diagonal r.P * E) := by
    have hd : diagonal r.P * E = Matrix.single i i (r.P i) := by
      ext j k
      by_cases hi : i = j <;> by_cases hj : i = k <;>
        simp [E, Matrix.diagonal_mul, Matrix.single, hi,hj] <;> subst_vars <;> simp_all
    rw [hd]
    change Matrix.single i i 1 * r.kernel * Matrix.single i i 1 = _
    rw [Matrix.single_mul_mul_single, one_mul, mul_one, kernel_diag]
    ext j k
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

theorem piece_trace (ha : 1 < a) (i : Fin 4) : r.amp (r.piece i) = r.τ (r.P i) := by
  rw [piece, map_smul, mul_assoc, amp_cyclic, mul_assoc,
    (r.kernel_proj ha).isIdempotentElem.eq]
  change (a / (a-1) : ℂ) • r.τ ((Matrix.single i i 1 * r.kernel).trace) = _
  rw [Matrix.trace_single_mul, one_smul, kernel_diag, map_smul, smul_smul, factor_eq ha, one_smul]

theorem piece_mem (ha : 1 < a) (i : Fin 4) :
    r.piece i ∈ starSubalgebra r.kernel (r.kernel_proj ha) := by
  apply (Subsemigroup.mem_corner_iff (r.kernel_proj ha).isIdempotentElem).mpr
  constructor
  · rw [piece, mul_smul_comm, ← mul_assoc, ← mul_assoc, (r.kernel_proj ha).isIdempotentElem.eq]
  · rw [piece, smul_mul_assoc, mul_assoc, (r.kernel_proj ha).isIdempotentElem.eq]

def cornerTrace (ha : 1 < a) : Corner r.kernel (r.kernel_proj ha) →ₗ[ℂ] ℂ where
  toFun x := r.amp (x : r.Mat) / (a-1 : ℂ)
  map_add' x y := by rw [corner_coe_add, map_add, add_div]
  map_smul' c x := by
    rw [corner_coe_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]

/-- Reflection in either direction, including the change of all four marginals. -/
def reflect (ha : 1 < a) : ScalarQuad (a/(a-1)) (fun i => t i/(a-1)) where
  A := Corner r.kernel (r.kernel_proj ha)
  τ := r.cornerTrace ha
  unit := by
    change r.amp r.kernel / (a-1 : ℂ) = 1
    rw [r.kernel_trace ha, div_self]
    exact_mod_cast (sub_pos.mpr ha).ne'
  cyclic x y := by
    change r.amp ((x : r.Mat)*(y : r.Mat)) / (a-1 : ℂ) =
      r.amp ((y : r.Mat)*(x : r.Mat)) / (a-1 : ℂ)
    rw [amp_cyclic]
  adj x := by
    change r.amp (star (x : r.Mat)) / (a-1 : ℂ) = star (r.amp (x : r.Mat) / (a-1 : ℂ))
    rw [amp_adj]
    simp [Complex.star_def]
  positive x := by
    change 0 ≤ (r.amp (star (x : r.Mat)*(x : r.Mat)) / (a-1 : ℂ)).re
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.div_ofReal_re]
    exact div_nonneg (r.amp_positive _) (sub_pos.mpr ha).le
  P i := ⟨r.piece i,r.piece_mem ha i⟩
  proj i := by
    constructor
    · exact Subtype.ext (r.piece_proj ha i).isIdempotentElem.eq
    · exact Subtype.ext (r.piece_proj ha i).isSelfAdjoint.star_eq
  total := by
    apply Subtype.ext
    rw [corner_coe_sum,corner_coe_smul,corner_coe_one,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_one]
    exact r.piece_total ha
  diag i := by
    change (r.amp (r.piece i) / (a-1 : ℂ)).re = _
    rw [piece_trace _ ha, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.div_ofReal_re, r.diag]

end SynchronousBinary.Tsirelson.ScalarQuad
