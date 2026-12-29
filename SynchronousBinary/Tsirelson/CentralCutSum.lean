import SynchronousBinary.Tsirelson.CentralCutComparison
import SynchronousBinary.Tsirelson.SmallSpectralCuts

/-! Central comparison for sums of projections and arbitrary trace scores. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson.CentralCut
open scoped ComplexOrder CStarAlgebra
open OperatorSupport VonNeumannOrder VonNeumannProjection HilbertMatrix MatrixSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
local notation "A" => M.toStarSubalgebra

/-- Test two sums of projections by comparing the diagonal matrices in
the amplification. Its central projections have the form I ⊗ Z. -/
theorem sum_comparison (τ σ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1) (hs : σ 1 = 1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hσ : ∀ a b, σ (a*b)=σ (b*a))
    {n : ℕ} (hn : 0 < n) (P Q : Fin n → A) (hP : ∀ i, IsStarProjection (P i))
    (hQ : ∀ i, IsStarProjection (Q i))
    (hcut : ∀ Z : A, IsStarProjection Z → (∀ B, Commute Z B) →
      Z ≠ 0 → (τ (Z * ∑ i, P i)).re < (τ (Z * ∑ i, Q i)).re) :
    (σ (∑ i, P i)).re ≤ (σ (∑ i, Q i)).re := by
  let Φ := amplificationEquiv (I := Fin n) M
  have hp (R : Fin n → A) (hr : ∀ i, IsStarProjection (R i)) :
      IsStarProjection (Φ (Matrix.diagonal R)) := by
    apply IsStarProjection.map
    apply isStarProjection_iff'.mpr
    constructor
    · simp only [Matrix.diagonal_mul_diagonal, (hr _).isIdempotentElem.eq]
    · simp [Matrix.star_eq_conjTranspose, (hr _).isSelfAdjoint.star_eq]
  have hcent (Z : (amplification (I := Fin n) M).toStarSubalgebra)
      (hZ : IsStarProjection Z) (hc : ∀ B, Commute Z B) (hz : Z ≠ 0) :
      ∃ z : A, IsStarProjection z ∧ (∀ B, Commute z B) ∧ z ≠ 0 ∧
        Z = Φ (Matrix.scalar (Fin n) z) := by
    have hm : Φ.symm Z ∈ Set.center (Matrix (Fin n) (Fin n) A) := by
      rw [Semigroup.mem_center_iff]
      intro X
      apply Φ.injective
      rw [map_mul, map_mul, show Φ.toRingEquiv (Φ.symm Z) = Z from Φ.apply_symm_apply Z]
      exact (hc _).eq.symm
    rw [Matrix.center_eq_scalar_image] at hm
    obtain ⟨z, hcz, he⟩ := hm
    have hpz := hZ.map Φ.symm
    rw [← he] at hpz
    have hi := congrArg (fun X : Matrix (Fin n) (Fin n) A => X ⟨0,hn⟩ ⟨0,hn⟩)
      hpz.isIdempotentElem.eq
    have ha := congrArg (fun X : Matrix (Fin n) (Fin n) A => X ⟨0,hn⟩ ⟨0,hn⟩)
      hpz.isSelfAdjoint.star_eq
    have hz' : Z = Φ (Matrix.scalar (Fin n) z) := by rw [he, Φ.apply_symm_apply]
    refine ⟨z, isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_, ?_, hz'⟩
    · simpa [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal] using hi
    · simpa [Matrix.star_apply, Matrix.scalar_apply] using ha
    · exact fun B => (Semigroup.mem_center_iff.mp hcz B).symm
    · intro h
      exact hz (by simpa [h] using hz')
  have h := projection_comparison _ (representedTrace Φ τ) (representedTrace Φ σ)
    (representedTrace_properties Φ τ ht htr).2 (representedTrace_properties Φ σ hs hσ).2
    _ _ (hp P hP) (hp Q hQ) (by
      intro Z hZ hc hz
      obtain ⟨z, hzp, hzc, hzn, rfl⟩ := hcent Z hZ hc hz
      rw [← map_mul, ← map_mul, representedTrace_map, representedTrace_map]
      simpa only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Finset.mul_sum, map_sum] using hcut z hzp hzc hzn)
  rw [representedTrace_map, representedTrace_map] at h
  simpa only [Matrix.diagonal_apply_eq, map_sum] using h

end SynchronousBinary.Tsirelson.CentralCut
