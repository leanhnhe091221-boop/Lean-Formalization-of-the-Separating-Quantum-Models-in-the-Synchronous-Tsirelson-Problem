import SynchronousBinary.Tsirelson.WordShiftBlocks
import SynchronousBinary.Tsirelson.EmbeddingCompression
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Normalization at a spectral corner. The inclusion of the new matrix
limit multiplies its trace by the mass of the chosen projection. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter MatrixAnalysis
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {ω : Ultrafilter ℕ} {C : MatrixState ω}

structure Corner (C : MatrixState ω) (e : C.A) where
  D : MatrixState ω
  incl : D.A →⋆ₙₐ[ℂ] C.A
  inj : Function.Injective incl
  unit : incl 1 = e
  onto : ∀ x, e * x * e = x → ∃ y, incl y = x
  trace : ∀ y, C.τ (incl y) = C.τ e * D.τ y

theorem MatrixState.corner (C : MatrixState ω) (hω : (ω : Filter ℕ) ≤ atTop)
    (e : C.A) (he : IsStarProjection e) (hp : 0 < C.real e) : Nonempty (Corner C e) := by
  let p := C.quotient.symm e
  have hτ : matrixUltratrace C.dims C.hd ω p = C.τ e := by
    unfold p
    rw [← C.preserves, C.quotient.apply_symm_apply]
  have hn : matrixUltratrace C.dims C.hd ω p ≠ 0 := by
    rw [hτ]
    exact fun h => hp.ne' (congrArg Complex.re h)
  obtain ⟨R⟩ := Compression.corner_model C.hd (he.map C.quotient.symm.toStarAlgHom) hn
  obtain ⟨N,σ,Φ,h1,htr,hfa,hno,hpr⟩ :=
    exists_normal_matrix_ultraproduct R.ranks R.positive ω hω
  let D : MatrixState ω := ⟨R.ranks,R.positive,N,σ,Φ,hpr,h1,htr,hfa,hno⟩
  let F : D.A →⋆ₙₐ[ℂ] C.A :=
    C.quotient.toNonUnitalStarAlgHom.comp (R.incl.comp D.quotient.symm.toNonUnitalStarAlgHom)
  refine ⟨⟨D,F,?_,?_,?_,?_⟩⟩
  · exact C.quotient.injective.comp (R.inj.comp D.quotient.symm.injective)
  · exact (congrArg C.quotient ((congrArg R.incl (map_one Φ.symm)).trans R.unit)).trans
      (C.quotient.apply_symm_apply e)
  · intro x hx
    obtain ⟨y,hy⟩ := R.onto (C.quotient.symm x) (by
      change C.quotient.symm e * C.quotient.symm x * C.quotient.symm e = _
      rw [← map_mul, ← map_mul, hx])
    refine ⟨D.quotient y, ?_⟩
    exact (congrArg C.quotient ((congrArg R.incl (Φ.symm_apply_apply y)).trans hy)).trans
      (C.quotient.apply_symm_apply x)
  · intro y
    have hy : matrixUltratrace R.ranks R.positive ω (Φ.symm y) = σ y :=
      (hpr (Φ.symm y)).symm.trans (congrArg σ (Φ.apply_symm_apply y))
    exact (C.preserves (R.incl (Φ.symm y))).trans
      ((R.trace (Φ.symm y)).trans (congrArg₂ (· * ·) hτ hy))

namespace Corner
variable {e : C.A} (F : Corner C e)

theorem real (he : IsStarProjection e) (y : F.D.A) :
    C.real (F.incl y) = C.real e * F.D.real y := by
  change (C.τ (F.incl y)).re = (C.τ e).re * (F.D.τ y).re
  rw [F.trace, Complex.mul_re, (Complex.nonneg_iff.mp (C.τ.map_nonneg he.nonneg)).2.symm,
    zero_mul, sub_zero]

theorem normalized {σ : C.A →ₗ[ℝ] ℝ} {w : ℝ} (he : IsStarProjection e)
    (hσ : σ = w • C.real) (hu : σ e = 1) (y : F.D.A) : σ (F.incl y) = F.D.real y := by
  rw [hσ] at hu ⊢
  change w * C.real e = 1 at hu
  change w * C.real (F.incl y) = _
  rw [F.real he, ← mul_assoc, hu, one_mul]

variable {I : Type*} [Fintype I]

theorem projection (P : Matrix I I C.A) (hp : IsStarProjection P)
    (support : ∀ i j, e * P i j * e = P i j) {κ : ℝ} (hs : (∑ i, P i i) = κ • e) :
    ∃ Q : Matrix I I F.D.A, IsStarProjection Q ∧ (∑ i, Q i i) = κ • (1:F.D.A) ∧
      ∀ i j, F.incl (Q i j) = P i j := by
  choose q hq using fun i j => F.onto (P i j) (support i j)
  let Q : Matrix I I F.D.A := q
  refine ⟨Q, ⟨?_,?_⟩,?_,hq⟩
  · change Q * Q = Q
    apply Matrix.ext
    intro i j
    apply F.inj
    rw [Matrix.mul_apply]
    simp only [Q, map_sum, map_mul, hq]
    rw [← Matrix.mul_apply, hp.isIdempotentElem.eq]
  · change star Q = Q
    apply Matrix.ext
    intro i j
    apply F.inj
    rw [Matrix.star_apply,map_star]
    change star (F.incl (q j i)) = F.incl (q i j)
    rw [hq, hq, ← Matrix.star_apply, hp.isSelfAdjoint.star_eq]
  · apply F.inj
    rw [map_sum, ← Complex.coe_smul, map_smul, F.unit, Complex.coe_smul]
    simp only [Q, hq, hs]

end Corner

theorem MatrixState.compress {I : Type*} (C : MatrixState ω) (hω : (ω : Filter ℕ) ≤ atTop)
    (e : C.A) (he : IsStarProjection e) (hp : 0 < C.real e) (X : I → C.A)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hb : ∀ i, ‖X i‖ ≤ 1) (hs : ∀ i, e * X i * e = X i) :
    ∃ D : MatrixState ω, ∃ Y : I → D.A, (∀ i, IsSelfAdjoint (Y i)) ∧ (∀ i, ‖Y i‖ ≤ 1) ∧
      (∀ i, D.real (Y i) = C.real (X i) / C.real e) ∧
      ∀ i j, D.real (Y i * Y j) = C.real (X i * X j) / C.real e := by
  obtain ⟨F⟩ := C.corner hω e he hp
  choose Y hY using fun i => F.onto (X i) (hs i)
  refine ⟨F.D,Y,?_,?_,?_,?_⟩
  · intro i
    change star (Y i) = _
    apply F.inj
    rw [map_star, hY, (hx i).star_eq]
  · intro i
    rw [← NonUnitalStarAlgHom.norm_map F.incl F.inj, hY]
    exact hb i
  · intro i
    rw [eq_div_iff hp.ne', mul_comm, ← F.real he, hY]
  · intro i j
    rw [eq_div_iff hp.ne', mul_comm, ← F.real he, map_mul, hY,hY]

end SynchronousBinary.Tsirelson.Word
