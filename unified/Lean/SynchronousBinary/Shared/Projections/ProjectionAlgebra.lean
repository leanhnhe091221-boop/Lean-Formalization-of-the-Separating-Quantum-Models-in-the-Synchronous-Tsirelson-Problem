import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.NoncommRing

namespace SynchronousBinary
section Ring
variable {A : Type*} [Ring A]

theorem complement_idempotent (p : A) (hp : p * p = p) :
    (1-p) * (1-p) = 1-p := by
  noncomm_ring [hp]

theorem projection_complement_mul (p : A) (hp : p * p = p) :
    p * (1-p) = 0 ∧ (1-p) * p = 0 := by
  constructor <;> noncomm_ring [hp]

/-- Appendix A, the two algebraic identities behind the two-projection
decomposition. No spectral decomposition is assumed or claimed here. -/
theorem difference_anticommute (p q : A) (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p-q) = -(p-q)*(p+q-1) := by
  noncomm_ring [hp, hq]

theorem difference_square (p q : A) (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p+q-1) = 1-(p-q)*(p-q) := by
  noncomm_ring [hp, hq]

/-- The compression identity used in Lemma `eight-blocks`. -/
theorem corner_product_trace (τ : A →+ ℝ)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (g e f : A) (hg : g*g=g) :
    τ ((g*e*g)*(g*f*g)) = τ (e*g*f*g) := by
  calc
    τ ((g*e*g)*(g*f*g)) = τ (g*(e*(g*g)*f*g)) := by
      congr 1
      noncomm_ring
    _ = τ ((e*(g*g)*f*g)*g) := hτ _ _
    _ = τ (e*g*f*g) := by
      simp only [hg, mul_assoc]

theorem trace_binary_complements (τ : A →+ ℝ) (hτ : τ 1 = 1)
    (p q : A) :
    τ (p*(1-q)) = τ p - τ (p*q) ∧
    τ ((1-p)*q) = τ q - τ (p*q) ∧
    τ ((1-p)*(1-q)) = 1 - τ p - τ q + τ (p*q) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, map_sub, hτ, true_and]
  ring

end Ring

section Matrices
variable {m n : ℕ}

/-- Algebraic Naimark dilation: an isometry gives a self-adjoint idempotent.
Constructing the isometry from positive square roots is a separate obligation. -/
theorem isometry_range_projection (L : Matrix (Fin m) (Fin n) ℂ)
    (hL : L.conjTranspose * L = 1) :
    IsMatrixProjection (L * L.conjTranspose) := by
  constructor
  · calc
      (L * L.conjTranspose) * (L * L.conjTranspose) =
          L * (L.conjTranspose * L) * L.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = L * L.conjTranspose := by rw [hL, Matrix.mul_one]
  · simp

theorem matrixMoments_symmetric {ι : Type*}
    (P : ι → Matrix (Fin n) (Fin n) ℂ) (i j : ι) :
    matrixMoments P i j = matrixMoments P j i := by
  simp only [matrixMoments, Matrix.trace_mul_comm (P i) (P j)]

theorem matrixMoments_diagonal {ι : Type*}
    (P : ι → Matrix (Fin n) (Fin n) ℂ)
    (hP : ∀ i, IsMatrixProjection (P i)) (i : ι) :
    matrixMoments P i i = (Matrix.trace (P i)).re / n := by
  simp only [matrixMoments, (hP i).1]

end Matrices
end SynchronousBinary
