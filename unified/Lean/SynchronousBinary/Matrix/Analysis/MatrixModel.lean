import SynchronousBinary.Shared.Traces.TracialMoments
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

noncomputable section
open scoped ComplexOrder
namespace SynchronousBinary

def normalizedMatrixTrace (d : ℕ) (hd : 0 < d) :
    PositiveTrace (Matrix (Fin d) (Fin d) ℂ) where
  toAddHom :=
    { toFun := fun a => (Matrix.trace a).re / d
      map_zero' := by simp
      map_add' := by intro a b; simp [Matrix.trace_add, add_div] }
  normalized := by
    have hn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [Matrix.trace_one, hn]
  cyclic := by
    intro a b
    dsimp
    rw [Matrix.trace_mul_comm]
  positive := by
    intro a
    apply div_nonneg
    · exact (Complex.nonneg_iff.mp
        (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg).1
    · positivity

theorem matrix_projection_is_projection {d : ℕ}
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsMatrixProjection P) :
    Projection P := hP

theorem matrixMoments_admissible {ι : Type*} {d : ℕ} (hd : 0 < d)
    (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsMatrixProjection (P i)) : Admissible (matrixMoments P) := by
  exact trace_projection_moments_admissible (normalizedMatrixTrace d hd) P hP

theorem matrixRealizable_admissible {ι : Type*} (m : Moments ι)
    (hm : MatrixRealizable m) : Admissible m := by
  obtain ⟨d, hd, P, hP, rfl⟩ := hm
  exact matrixMoments_admissible hd P hP

theorem matrixRealizable_synchronous {ι : Type*} (m : Moments ι)
    (hm : MatrixRealizable m) : SynchronousTable (binaryTable m) :=
  binaryTable_of_admissible m (matrixRealizable_admissible m hm)

theorem matrixApproximable_admissible {ι : Type*} (m : Moments ι)
    (hm : MatrixApproximable m) : Admissible m := by
  have hs : ∀ i j, m i j ≤ m j i := by
    intro i j
    by_contra h
    have hd : 0 < (m i j-m j i)/4 := by linarith
    obtain ⟨n, hn, he⟩ := hm _ hd
    have hsym := (matrixRealizable_admissible n hn).1 i j
    have h₁ := abs_lt.mp (he i j)
    have h₂ := abs_lt.mp (he j i)
    linarith
  refine ⟨fun i j => le_antisymm (hs i j) (hs j i), ?_, ?_, ?_⟩
  · intro i j
    by_contra h
    have hd : 0 < -m i j/2 := by linarith
    obtain ⟨n, hn, he⟩ := hm _ hd
    have hpos := (matrixRealizable_admissible n hn).2.1 i j
    have h₁ := abs_lt.mp (he i j)
    linarith
  · intro i j
    by_contra h
    have hd : 0 < (m i j-m i i)/4 := by linarith
    obtain ⟨n, hn, he⟩ := hm _ hd
    have hle := (matrixRealizable_admissible n hn).2.2.1 i j
    have h₁ := abs_lt.mp (he i j)
    have h₂ := abs_lt.mp (he i i)
    linarith
  · intro i j
    by_contra h
    have hd : 0 < (m i i+m j j-1-m i j)/4 := by linarith
    obtain ⟨n, hn, he⟩ := hm _ hd
    have hle := (matrixRealizable_admissible n hn).2.2.2 i j
    have h₁ := abs_lt.mp (he i j)
    have h₂ := abs_lt.mp (he i i)
    have h₃ := abs_lt.mp (he j j)
    linarith

theorem matrixApproximable_synchronous {ι : Type*} (m : Moments ι)
    (hm : MatrixApproximable m) : SynchronousTable (binaryTable m) :=
  binaryTable_of_admissible m (matrixApproximable_admissible m hm)

end SynchronousBinary
