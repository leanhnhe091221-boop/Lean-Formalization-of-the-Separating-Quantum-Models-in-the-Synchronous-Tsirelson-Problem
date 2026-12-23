import SynchronousBinary.Four.Exact.Hull
import SynchronousBinary.Four.Exact.ExtremeHull
import SynchronousBinary.Four.Exact.Clifford
import SynchronousBinary.Shared.Traces.FiniteTracialMomentConvexity
import SynchronousBinary.Shared.Traces.NormalTracialMomentModels
import SynchronousBinary.Four.Approximation.FourProjectionApproximation

/-!
# Section 4.3. Exact realizations of moments of four projections

At an extreme point a single matrix algebra with its normalized trace
suffices. For a general point we allow a finite-dimensional algebra with
an arbitrary normalized tracial state, as in the definition of Dfin.
-/
noncomputable section
namespace SynchronousBinary
open QuantumCorrelations
open scoped ComplexOrder

namespace FourExact

lemma candidate_matrix {m : Moment} (hm : m ∈ candidates) : MatrixRealizable m := by
  rcases hm.2 with hz | ⟨d,hd,h,_⟩
  · exact (half_realized hm.1 ((deviation_eq_zero m).mp hz)).matrix (by decide)
  · exact h.matrix hd

/-- Theorem 3.1, applied to the normal realization from the definition of D(4). -/
lemma normal_approx {m : Moment} (hm : m ∈ normalTracialMomentSet (Fin 4)) :
    MatrixApproximable m := by
  obtain ⟨r⟩ := hm
  obtain ⟨A,hA,hO,hS,τ,P,h1,htr,hP,ht,_⟩ := normal_model_cstar_moments r
  have he : m = (fun i j => (τ (P i * P j)).re) := funext fun i => funext (ht i)
  rw [he]
  exact four_projection_matrixApproximable τ h1 htr P hP

theorem normal_eq_approximation :
    normalTracialMomentSet (Fin 4) = {m : Moment | MatrixApproximable m} := by
  refine Set.Subset.antisymm (fun _ hm => normal_approx hm) ?_
  rw [matrixApproximable_set_eq_closure]
  apply closure_minimal _ normal_tracial_moments_compact_convex.1.isClosed
  intro m hm
  have hf : m ∈ finiteNormalTracialMomentSet (Fin 4) := by
    rw [finite_normal_tracial_moment_set_eq]
    exact matrixRealizable_finiteTracial hm
  obtain ⟨r,_⟩ := hf
  exact ⟨r⟩

/-- The matrix trace is real on a product of two projections. This
recovers the full complex moment identities from the real coordinates. -/
lemma RealizedAt.complex_moments {d : ℕ} {m : Moment} (h : RealizedAt d m) :
    ∃ P : Fin 4 → Mat d, (∀ i, IsStarProjection (P i)) ∧
      ∀ i j, (P i * P j).trace / (d : ℂ) = (m i j : ℂ) := by
  obtain ⟨P,hP,rfl⟩ := h
  refine ⟨P,hP,fun i j => ?_⟩
  have him := (Complex.nonneg_iff.mp (matrix_projection_pair_nonneg _ _ (hP i) (hP j))).2
  rw [matrixMoments,Complex.ofReal_div,Complex.ofReal_natCast]
  congr 1
  exact Complex.ext rfl him.symm

end FourExact

open FourExact

/-- Proposition 4.4, including (4.9), for extreme points of D(4).
Both conclusions give a single full matrix algebra and its normalized trace. -/
theorem four_extreme_moment_matrix_size {m : Moments (Fin 4)}
    (hm : m ∈ Set.extremePoints ℝ (normalTracialMomentSet (Fin 4))) :
    ((∃ i, m i i ≠ 1 / 2) →
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) = (Real.sqrt (∑ i, (m i i - 1 / 2)^2))⁻¹ ∧
        ∃ P : Fin 4 → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsStarProjection (P i)) ∧
          ∀ i j, (P i * P j).trace / (d : ℂ) = (m i j : ℂ)) ∧
    ((∀ i, m i i = 1 / 2) →
      ∃ P : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, IsStarProjection (P i)) ∧
        ∀ i j, (P i * P j).trace / (4 : ℂ) = (m i j : ℂ)) := by
  rw [normal_eq_approximation] at hm
  constructor
  · intro hn
    obtain ⟨d,hd,hr,he⟩ := extreme_noncentral hm hn
    exact ⟨d,hd,he,hr.complex_moments⟩
  · intro hh
    simpa only [Nat.cast_ofNat] using (half_realized (extreme_candidate hm).1 hh).complex_moments

theorem four_extreme_moment_matrix {m : Moments (Fin 4)}
    (hm : m ∈ Set.extremePoints ℝ (normalTracialMomentSet (Fin 4))) :
    MatrixRealizable m := by
  rw [normal_eq_approximation] at hm
  exact candidate_matrix (extreme_candidate hm)

/-- Every element of D(4) is a finite convex combination of extreme points. -/
theorem four_moment_eq_convexHull_extreme :
    normalTracialMomentSet (Fin 4) =
      convexHull ℝ (Set.extremePoints ℝ (normalTracialMomentSet (Fin 4))) :=
  (convexHull_extremePoints_of_compact normal_tracial_moments_compact_convex.1
    normal_tracial_moments_compact_convex.2).symm

/-- Theorem 4.1, moment formulation: Dfin(4) = D(4). -/
theorem four_normal_tracial_moment_eq :
    finiteNormalTracialMomentSet (Fin 4) = normalTracialMomentSet (Fin 4) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro m ⟨r,_⟩
    exact ⟨r⟩
  rw [finite_normal_tracial_moment_set_eq, four_moment_eq_convexHull_extreme]
  exact convexHull_min (fun _ hm => matrixRealizable_finiteTracial (four_extreme_moment_matrix hm))
    finiteTracialRealizable_convex

/-- In four variables membership in the closed matrix moment body
already implies exact realization by a finite tracial algebra. -/
theorem FourExact.approximation_eq_finite :
    {m : Moment | MatrixApproximable m} = {m : Moment | FiniteTracialRealizable m} := by
  rw [← normal_eq_approximation, ← finite_normal_tracial_moment_set_eq,
    four_normal_tracial_moment_eq]

/-- Exact counterpart of the four-projection approximation theorem for an
arbitrary C*-algebra and a normalized positive tracial functional. -/
theorem four_projection_exact
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (htr : ∀ a b : A, τ (a * b) = τ (b * a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    FiniteTracialRealizable (fun i j => (τ (P i * P j)).re) := by
  change (fun i j => (τ (P i * P j)).re) ∈ {m : Moment | FiniteTracialRealizable m}
  rw [← approximation_eq_finite]
  exact four_projection_matrixApproximable τ hτ htr P hP

end SynchronousBinary
