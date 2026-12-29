import SynchronousBinary.Tsirelson.WordShiftLimit
import SynchronousBinary.MatrixUltraproductFactor
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! Passage of a projection with scalar partial trace to the second
matrix limit, retaining the first and all ordered second moments of
the blocks. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ENNReal Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

theorem MatrixState.factor {ω : Ultrafilter ℕ} (C : MatrixState ω) :
    VonNeumannFactor.IsFactor C.M :=
  matrixQuotient_equiv_isFactor C.dims C.hd ω C.M C.quotient

theorem MatrixState.cyclic {ω : Ultrafilter ℕ} (C : MatrixState ω) (a b : C.A) :
    C.real (a*b) = C.real (b*a) := congrArg Complex.re (C.tr a b)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem block_norm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (P : Matrix I I A) (hp : IsStarProjection P) (i j : I) : ‖P i j‖ ≤ 1 := by
  let Φ : Matrix I I A ≃⋆ₐ[ℂ] CStarMatrix I I A := CStarMatrix.ofMatrixStarAlgEquiv
  exact (show ‖(Φ P) i j‖ ≤ ‖Φ P‖ from CStarMatrix.norm_entry_le_norm).trans
    (hp.map Φ.toStarAlgHom).norm_le

namespace Shift
variable (C : ℕ → MatrixState U)

private lemma ext_eval (s t : Sections C) (h : ∀ i, evaluate C i s = evaluate C i t) : s = t :=
  Subtype.ext (funext h)

/-- A single tracial matrix quotient realizes all limiting moments.
Both the projection and the partial trace equations hold as operator
equalities there, allowing direct application of Lemma 8.1. -/
theorem projection_limit (P : ∀ n, Matrix I I (C n).A)
    (hp : ∀ n, IsStarProjection (P n)) {κ : ℝ}
    (ht : ∀ n, (∑ i, P n i i) = κ • (1 : (C n).A)) :
    ∃ Q : Matrix I I (limit C).A, IsStarProjection Q ∧
      (∑ i, Q i i) = κ • (1 : (limit C).A) ∧
      (∀ i j, Tendsto (fun n => (C n).real (P n i j)) (U : Filter ℕ)
        (𝓝 ((limit C).real (Q i j)))) ∧
      ∀ i j k l, Tendsto (fun n => (C n).real (P n i j * P n k l)) (U : Filter ℕ)
        (𝓝 ((limit C).real (Q i j * Q k l))) := by
  let s : I → I → Sections C := fun i j => ⟨fun n => P n i j, memℓp_infty
    ⟨1, by rintro _ ⟨n,rfl⟩; exact block_norm _ (hp n) i j⟩⟩
  have hs (n i j) : evaluate C n (s i j) = P n i j := rfl
  let Q : Matrix I I (limit C).A := fun i j => toLimit C (s i j)
  refine ⟨Q, ⟨?_, ?_⟩, ?_, fun i j => real_limit C (s i j), ?_⟩
  · change Q * Q = Q
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [Q, ← map_mul, ← map_sum]
    apply congrArg (toLimit C)
    apply ext_eval C
    intro n
    rw [map_sum]
    simp only [map_mul, hs, ← Matrix.mul_apply, (hp n).isIdempotentElem.eq]
  · change star Q = Q
    apply Matrix.ext
    intro i j
    simp only [Matrix.star_apply, Q, ← map_star]
    apply congrArg (toLimit C)
    apply ext_eval C
    intro n
    rw [map_star, hs, hs, ← Matrix.star_apply, (hp n).isSelfAdjoint.star_eq]
  · simp only [Q, ← map_sum]
    rw [← Complex.coe_smul, ← map_one (toLimit C), ← map_smul]
    apply congrArg (toLimit C)
    apply ext_eval C
    intro n
    simp only [map_sum, hs, ht, map_smul, map_one]
    rw [Complex.coe_smul]
  · intro i j k l
    simp only [Q, ← map_mul]
    simpa only [map_mul, hs] using real_limit C (s i j * s k l)

end Shift
end SynchronousBinary.Tsirelson.Word
