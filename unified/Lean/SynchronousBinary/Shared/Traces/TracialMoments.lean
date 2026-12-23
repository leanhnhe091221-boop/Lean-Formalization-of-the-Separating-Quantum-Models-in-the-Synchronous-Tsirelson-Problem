import SynchronousBinary.Shared.Correlations.Binary
import SynchronousBinary.Shared.Projections.ProjectionAlgebra

namespace SynchronousBinary
section Tracial
variable {A : Type*} [Ring A] [StarRing A]

/-- The real trace identities needed for the following algebraic lemmas.
This is deliberately not a definition of a von Neumann algebra or of C_qc. -/
structure PositiveTrace (A : Type*) [Ring A] [StarRing A] where
  toAddHom : A →+ ℝ
  normalized : toAddHom 1 = 1
  cyclic : ∀ a b, toAddHom (a*b) = toAddHom (b*a)
  positive : ∀ a, 0 ≤ toAddHom (star a*a)

def Projection (p : A) : Prop := p*p=p ∧ star p=p

theorem Projection.complement {p : A} (hp : Projection p) : Projection (1-p) := by
  exact ⟨complement_idempotent p hp.1, by simp [hp.2]⟩

theorem trace_projection_product_nonneg (τ : PositiveTrace A)
    (p q : A) (hp : Projection p) (hq : Projection q) :
    0 ≤ τ.toAddHom (p*q) := by
  have he : star (p*q)*(p*q) = q*p*q := by
    simp only [star_mul, hp.2, hq.2]
    calc
      (q*p)*(p*q) = q*(p*p)*q := by simp only [mul_assoc]
      _ = q*p*q := by rw [hp.1]
  have h := τ.positive (p*q)
  rw [he, τ.cyclic (q*p) q] at h
  rw [τ.cyclic p q]
  simpa only [← mul_assoc, hq.1] using h

theorem trace_projection_moments_admissible {ι : Type*}
    (τ : PositiveTrace A) (P : ι → A) (hP : ∀ i, Projection (P i)) :
    Admissible (fun i j => τ.toAddHom (P i*P j)) := by
  refine ⟨fun i j => τ.cyclic _ _, ?_, ?_, ?_⟩
  · intro i j
    exact trace_projection_product_nonneg τ _ _ (hP i) (hP j)
  · intro i j
    have h := trace_projection_product_nonneg τ (P i) (1-P j) (hP i)
      (hP j).complement
    rw [(trace_binary_complements τ.toAddHom τ.normalized (P i) (P j)).1] at h
    dsimp
    rw [(hP i).1]
    linarith
  · intro i j
    have h := trace_projection_product_nonneg τ (1-P i) (1-P j)
      (hP i).complement (hP j).complement
    rw [(trace_binary_complements τ.toAddHom τ.normalized (P i) (P j)).2.2] at h
    dsimp
    rw [(hP i).1, (hP j).1]
    linarith

theorem trace_projection_table {ι : Type*}
    (τ : PositiveTrace A) (P : ι → A) (hP : ∀ i, Projection (P i)) :
    SynchronousTable (binaryTable (fun i j => τ.toAddHom (P i*P j))) :=
  binaryTable_of_admissible _ (trace_projection_moments_admissible τ P hP)

end Tracial
end SynchronousBinary
