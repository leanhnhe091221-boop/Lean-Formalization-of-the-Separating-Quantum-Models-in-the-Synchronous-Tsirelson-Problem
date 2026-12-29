import SynchronousBinary.Definitions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-! Explicit matrix models for the balanced slice (§3.5).

For the plane, take the spectral projection for eigenvalue +1 of the
symmetry x σ_z + y σ_x. For four coordinates we use the off-diagonal
symmetry whose upper right block is the unit quaternion associated to x.
-/
noncomputable section
namespace SynchronousBinary.Tsirelson
variable {ι : Type*}

private def pauliPlane (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑((1+x)/2), ↑(y/2); ↑(y/2), ↑((1-x)/2)]

private lemma pauliPlane_projection (x y : ℝ) (h : x^2 + y^2 = 1) :
    IsMatrixProjection (pauliPlane x y) := by
  constructor
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [pauliPlane, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith only [h]
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [pauliPlane, Matrix.conjTranspose_apply]

/-- Every planar Gram matrix gives balanced moments in size two. -/
theorem planar_realization (x y : ι → ℝ) (unit : ∀ i, x i ^ 2 + y i ^ 2 = 1) :
    ∃ P : ι → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, IsMatrixProjection (P i)) ∧
      (∀ i j, matrixMoments P i j = (1 + x i * x j + y i * y j)/4) := by
  refine ⟨fun i => pauliPlane (x i) (y i), fun i => pauliPlane_projection _ _ (unit i), ?_⟩
  intro i j
  simp [matrixMoments, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    pauliPlane]
  ring

/-- In dimension one an idempotent has normalized trace zero or one. -/
theorem half_not_size_one [Nonempty ι] {m : Moments ι} (hm : ∀ i, m i i = 1/2) :
    ¬ ∃ P : ι → Matrix (Fin 1) (Fin 1) ℂ,
      (∀ i, IsMatrixProjection (P i)) ∧ m = matrixMoments P := by
  rintro ⟨P, hp, rfl⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := hm i
  simp [matrixMoments, (hp i).1, Matrix.trace, Matrix.diag] at h
  have e : P i 0 0 * P i 0 0 = P i 0 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun Q : Matrix (Fin 1) (Fin 1) ℂ => Q 0 0) (hp i).1
  have z : P i 0 0 * (P i 0 0 - 1) = 0 := by rw [mul_sub, mul_one, e, sub_self]
  rcases mul_eq_zero.mp z with h₀ | h₁
  · rw [h₀, Complex.zero_re] at h
    norm_num at h
  · rw [sub_eq_zero.mp h₁, Complex.one_re] at h
    norm_num at h

private def pauliFour (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![⟨1/2, 0⟩, 0, ⟨a/2, b/2⟩, ⟨c/2, d/2⟩;
     0, ⟨1/2, 0⟩, ⟨-c/2, d/2⟩, ⟨a/2, -b/2⟩;
     ⟨a/2, -b/2⟩, ⟨-c/2, -d/2⟩, ⟨1/2, 0⟩, 0;
     ⟨c/2, -d/2⟩, ⟨a/2, b/2⟩, 0, ⟨1/2, 0⟩]

set_option maxHeartbeats 1500000 in
private lemma pauliFour_projection (a b c d : ℝ) (h : a^2 + b^2 + c^2 + d^2 = 1) :
    IsMatrixProjection (pauliFour a b c d) := by
  constructor
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [pauliFour, Matrix.mul_apply, Fin.sum_univ_four] <;>
      linarith only [h]
  · apply Matrix.ext
    intro i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [pauliFour, Matrix.conjTranspose_apply] <;> ring

set_option maxHeartbeats 800000 in
/-- Four real unit-vector coordinates suffice to realize the balanced
moment matrix by four-dimensional complex projections. -/
theorem four_space_realization (x : ι → Fin 4 → ℝ) (unit : ∀ i, ∑ k, x i k ^ 2 = 1) :
    ∃ P : ι → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, IsMatrixProjection (P i)) ∧
      (∀ i j, matrixMoments P i j = (1 + ∑ k, x i k * x j k)/4) := by
  refine ⟨fun i => pauliFour (x i 0) (x i 1) (x i 2) (x i 3), ?_, ?_⟩
  · intro i
    apply pauliFour_projection
    simpa [Fin.sum_univ_four] using unit i
  · intro i j
    simp [matrixMoments, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, pauliFour]
    ring

end SynchronousBinary.Tsirelson
