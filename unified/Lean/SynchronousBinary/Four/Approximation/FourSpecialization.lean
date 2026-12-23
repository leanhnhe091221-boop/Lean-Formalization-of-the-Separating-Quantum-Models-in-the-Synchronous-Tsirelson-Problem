import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic

/-! Algebraically independent parameters preserve every nonzero specialized
minor. The bound concerns actual matrix column-space ranks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary
namespace FourSpecialization

open Matrix MvPolynomial

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem determinant_nonzero_of_specialization {σ n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℚ)) (c : σ → L)
    (hc : AlgebraicIndependent ℚ c) (v : σ → ℚ)
    (hv : (M.map (MvPolynomial.eval v)).det ≠ 0) :
    (M.map (MvPolynomial.aeval c)).det ≠ 0 := by
  intro h
  have he : MvPolynomial.aeval c M.det = (M.map (MvPolynomial.aeval c)).det :=
    (MvPolynomial.aeval c).map_det M
  have hpoly : M.det = 0 :=
    hc.eq_zero_of_aeval_eq_zero M.det (he.trans h)
  apply hv
  have he' : MvPolynomial.eval v M.det = (M.map (MvPolynomial.eval v)).det :=
    (MvPolynomial.eval v).map_det M
  simpa only [hpoly, map_zero] using he'.symm

theorem minor_rank_lower_bound {σ m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ ℚ)) (c : σ → L)
    (hc : AlgebraicIndependent ℚ c) (v : σ → ℚ)
    (r : ℕ) (rows : Fin r → m) (cols : Fin r → n)
    (hv : ((M.map (MvPolynomial.eval v)).submatrix rows cols).det ≠ 0) :
    r ≤ (M.map (MvPolynomial.aeval c)).rank := by
  have hn := determinant_nonzero_of_specialization (M.submatrix rows cols) c hc v hv
  change ((M.map (MvPolynomial.aeval c)).submatrix rows cols).det ≠ 0 at hn
  have hr : ((M.map (MvPolynomial.aeval c)).submatrix rows cols).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hn
  have hle := Matrix.rank_submatrix_le (M.map (MvPolynomial.aeval c)) rows cols
  simpa only [hr, Fintype.card_fin] using hle

theorem rational_rank_le_generic_square {σ n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℚ)) (c : σ → L)
    (hc : AlgebraicIndependent ℚ c) (v : σ → ℚ) :
    (M.map (MvPolynomial.eval v)).rank ≤ (M.map (MvPolynomial.aeval c)).rank := by
  let M₀ := M.map (MvPolynomial.eval v)
  obtain ⟨V,U,e,hV,hU,hform⟩ := Matrix.exists_rank_normal_form M₀
  let Q := (V.map MvPolynomial.C) * M * (U.map MvPolynomial.C)
  let rows : Fin M₀.rank → n := fun i => e.symm (Sum.inl i)
  have hQ : Q.map (MvPolynomial.eval v) = V*M₀*U := by
    simp only [Q, Matrix.map_mul]
    congr 2 <;> ext i j <;> simp
  have hminor : (Q.map (MvPolynomial.eval v)).submatrix rows rows = 1 := by
    rw [hQ, hform]
    ext i j
    simp [rows, Matrix.submatrix_apply]
  have hr := minor_rank_lower_bound Q c hc v M₀.rank rows rows
    (by rw [hminor, Matrix.det_one]; exact one_ne_zero)
  apply hr.trans
  simp only [Q, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The rectangular case is reduced to a square matrix by a transpose product;
only the rational specialization needs the sum-of-squares identity.
The generic field may in particular be complex. -/
theorem rational_rank_le_generic {σ m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n (MvPolynomial σ ℚ)) (c : σ → L)
    (hc : AlgebraicIndependent ℚ c) (v : σ → ℚ) :
    (M.map (MvPolynomial.eval v)).rank ≤ (M.map (MvPolynomial.aeval c)).rank := by
  have h := rational_rank_le_generic_square (M.transpose*M) c hc v
  simp only [Matrix.map_mul] at h
  change ((M.map (MvPolynomial.eval v)).transpose * M.map (MvPolynomial.eval v)).rank ≤
    ((M.map (MvPolynomial.aeval c)).transpose * M.map (MvPolynomial.aeval c)).rank at h
  rw [Matrix.rank_transpose_mul_self] at h
  exact h.trans (Matrix.rank_mul_le_right _ _)

end FourSpecialization
end SynchronousBinary
