import SynchronousBinary.Six.Clocks.SixMomentCriterion
import SynchronousBinary.Shared.Traces.DiffuseComplexMomentRealization
import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace

/-! The sixth projection in the manuscript is a test, not a sixth prescribed clock
coordinate. Under equality at six questions a *single* matrix ultraproduct matches
all five rows and dominates the positive-part trace of the chosen affine pencil. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter TracialPositivePart
open scoped ComplexOrder CStarAlgebra

private def affine {A : Type*} [CStarAlgebra A] (P : Fin 5 → A) (c : ℝ) (w : Fin 5 → ℝ) : A :=
  c • 1 + ∑ i, w i • P i

private theorem affine_sa {A : Type*} [CStarAlgebra A] (P : Fin 5 → A)
    (hP : ∀ i, IsStarProjection (P i)) (c : ℝ) (w : Fin 5 → ℝ) : IsSelfAdjoint (affine P c w) :=
  ((IsSelfAdjoint.all c).smul (IsSelfAdjoint.one A)).add
    (isSelfAdjoint_sum _ fun i _ => (IsSelfAdjoint.all _).smul (hP i).isSelfAdjoint)

private theorem test_pairing {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (R : A) (P : Fin 5 → A) (c : ℝ) (w : Fin 5 → ℝ) :
    τ (R * affine P c w) = (c : ℂ) * τ R + ∑ i, (w i : ℂ) * τ (R * P i) := by
  simp only [affine, mul_add, mul_smul_comm, mul_one, Finset.mul_sum, map_add, map_sum,
    ← Complex.coe_smul, map_smul, smul_eq_mul]

theorem five_projection_test_in_ultraproduct
    (heq : qa (Fin 6) = qc (Fin 6))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (hσ : σ 1 = 1)
    (hcyc : ∀ a b, σ (a*b) = σ (b*a)) (P : Fin 5 → N.toStarSubalgebra)
    (hP : ∀ i, IsStarProjection (P i)) (c : ℝ) (w : Fin 5 → ℝ) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : Fin 5 → M.toStarSubalgebra),
        VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1 = 1 ∧
        (∀ a b, τ (a*b) = τ (b*a)) ∧ (∀ a, τ (star a*a) = 0 → a = 0) ∧
        VonNeumannProjection.NormalOnPositive M τ ∧
        (∀ x, τ (F x) = matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
        (∀ i, IsStarProjection (Q i)) ∧ (∀ i j, τ (Q i*Q j) = σ (P i*P j)) ∧
        (σ (c • 1 + ∑ i, w i • P i)⁺).re ≤ (τ (c • 1 + ∑ i, w i • Q i)⁺).re := by
  obtain ⟨R, hR, htest, _⟩ := positive_part_trace_maximum N σ hcyc _ (affine_sa P hP c w)
  let X : Fin 6 → N.toStarSubalgebra := Fin.snoc P R
  have hX (i : Fin 6) : IsStarProjection (X i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [X, Fin.snoc_last, Fin.snoc_castSucc] using hR
    · simpa only [X, Fin.snoc_last, Fin.snoc_castSucc] using hP j
  obtain ⟨r, _⟩ := cstar_normal_tracial_realization σ hσ hcyc X hX
  have hm := (equality_iff_all_moments _).mp heq _ ⟨r⟩
  obtain ⟨dims, hd, M, τ, F, Y, hfac, hdif, hτ, htr, hf, hn, hF, hY, matchY⟩ :=
    matrixApproximable_scaled_projection_diffuse_realization σ hcyc X hX 1 (by simpa using hm)
  have match' (i j : Fin 6) : τ (Y i * Y j) = σ (X i * X j) := by simpa using matchY i j
  let Q (i : Fin 5) := Y i.castSucc
  let S := Y (Fin.last 5)
  have hS : IsStarProjection S := hY _
  have hQ (i : Fin 5) : IsStarProjection (Q i) := hY _
  have hSσ : τ S = σ R := by
    rw [← hS.isIdempotentElem.eq, ← hR.isIdempotentElem.eq]
    simpa only [S, X, Fin.snoc_last] using match' (Fin.last 5) (Fin.last 5)
  have hSP (i : Fin 5) : τ (S * Q i) = σ (R * P i) := by
    simpa only [S, Q, X, Fin.snoc_last, Fin.snoc_castSucc] using match' (Fin.last 5) i.castSucc
  refine ⟨dims, hd, M, τ, F, Q, hfac, hdif, hτ, htr, hf, hn, hF, hQ, ?_, ?_⟩
  · intro i j
    simpa [Q, X] using match' i.castSucc j.castSucc
  · change (σ (affine P c w)⁺).re ≤ (τ (affine Q c w)⁺).re
    rw [← htest]
    have ev : τ (S * affine Q c w) = σ (R * affine P c w) := by
      simp only [test_pairing, hSσ, hSP]
    rw [← ev]
    exact projection_pairing_le_posPart τ htr _ _ hS (affine_sa Q hQ c w)

end SynchronousBinary.Six
