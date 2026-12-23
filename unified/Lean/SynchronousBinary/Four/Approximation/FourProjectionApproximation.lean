import SynchronousBinary.Four.Growth.GrowthMatrixApproximation
import SynchronousBinary.Four.Approximation.FourTracialMaximum

/-! Four projections under any normalized positive tracial state admit finite matrix approximation. -/
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder

theorem four_projection_matrixApproximable
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b : A, τ (a*b)=τ (b*a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  by_contra hnot
  obtain ⟨f,r,hr,hg⟩ := FourGraded.counterexample_has_subexponential_realization τ hτ htr P hP hnot
  exact hr (GrowthAnalysis.subexponential_trace_matrixApproximable r.trace r.normalized
    r.cyclic r.faithful r.projections r.isProjection hg)


lemma positive_trace_projection_pair_nonneg
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b : A, τ (a*b)=τ (b*a))
    (P Q : A) (hP : IsStarProjection P) (hQ : IsStarProjection Q) : 0 ≤ τ (P*Q) := by
  have he : τ (Q*P*Q)=τ (P*Q) := by
    rw [htr (Q*P) Q,← mul_assoc,hQ.isIdempotentElem.eq,htr Q P]
  rw [← he]
  exact τ.map_nonneg (hQ.isSelfAdjoint.conjugate_nonneg hP.nonneg)

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma matrix_projection_pair_nonneg {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : 0 ≤ (P*Q).trace := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (hQ.isSelfAdjoint.conjugate_nonneg hP.nonneg)).trace_nonneg
  rwa [Matrix.trace_mul_cycle Q P Q,hQ.isIdempotentElem.eq,Matrix.trace_mul_comm] at h

/-- The complex-norm form of the paper's four-projection approximation theorem. -/
theorem four_projection_complex_approximation
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b : A, τ (a*b)=τ (b*a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0<ε) :
    ∃ d : ℕ, 0<d ∧ ∃ E : Fin 4 → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, IsStarProjection (E i)) ∧
      ∀ i j, ‖τ (P i*P j)-(E i*E j).trace/(d:ℂ)‖ < ε := by
  obtain ⟨m,⟨d,hd,E,hE,rfl⟩,he⟩ := four_projection_matrixApproximable τ hτ htr P hP ε hε
  have hEs (i : Fin 4) : IsStarProjection (E i) := ⟨(hE i).1,(hE i).2⟩
  refine ⟨d,hd,E,hEs,fun i j => ?_⟩
  have hτim := (Complex.nonneg_iff.mp (positive_trace_projection_pair_nonneg τ htr _ _ (hP i) (hP j))).2
  have hEim := (Complex.nonneg_iff.mp (matrix_projection_pair_nonneg _ _ (hEs i) (hEs j))).2
  have ha : τ (P i*P j)=((τ (P i*P j)).re:ℂ) := by
    apply Complex.ext <;> simp [hτim]
  have hb : (E i*E j).trace=((E i*E j).trace.re:ℂ) := by
    apply Complex.ext <;> simp [hEim]
  rw [ha,hb]
  have hc : (((E i*E j).trace.re:ℂ)/(d:ℂ)) = (((E i*E j).trace.re/(d:ℝ):ℝ):ℂ) := by simp
  rw [hc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact he i j

end SynchronousBinary
