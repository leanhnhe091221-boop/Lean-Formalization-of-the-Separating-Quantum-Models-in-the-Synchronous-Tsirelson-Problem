import SynchronousBinary.Eight.Words.CyclicWordScalarData
import SynchronousBinary.Eight.Clocks.MatchedClockOriginalCoordinates

/-! Clock rigidity for an actual primitive mixed binary cyclic word. The
normalized scalar levels are constructed from its binary integer numerators;
no level distinctness, recurrence, endpoint or orbit hypotheses are assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannFactor BinaryWord
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem primitive_word_clock_rigidity (k : ℕ) (e : Fin k → Bool)
    (hp : Primitive k (finRotate k) e)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) :
    ∃ (r : ℝ) (x : Fin k → ℝ) (i₀ : Fin k),
      r=((2^k-1:ℕ):ℝ)/(numeral (orbitWord k (finRotate k) e i₀):ℝ) ∧
      (∀ i, x i=(numeral (orbitWord k (finRotate k) e i):ℝ)/
        (numeral (orbitWord k (finRotate k) e i₀):ℝ)) ∧
      1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if e i then 1 else 0)) ∧ x i₀=1 ∧
      ∀ (M : VonNeumannAlgebra H), IsFactor M →
        ∀ (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
        (∀ a b, τ (a*b)=τ (b*a)) → (∀ a, τ (star a*a)=0 → a=0) → τ 1=1 →
        VonNeumannProjection.NormalOnPositive M τ →
        ∀ (P : Fin 6 → M.toStarSubalgebra), (∀ i, IsStarProjection (P i)) →
        (∀ i j, τ (P i*P j)=ClockScalar.trace
          (ClockScalar.allSix x (finRotate k).symm e i₀ i*ClockScalar.allSix x (finRotate k).symm e i₀ j)) →
        ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
          let K := (L:H →L[ℂ] H).range.topologicalClosure
          ∃ (N : VonNeumannAlgebra K)
            (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) N.toStarSubalgebra)
            (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
            IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
            (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
            (∀ a, τ a=1/(2*k:ℂ)*(∑ i, ρ (Φ a i i))) ∧
            (∀ a : Fin 6, Φ (P a)=(fun i j =>
              ClockScalar.allSix x (finRotate k).symm e i₀ a i j • (1:N.toStarSubalgebra))) := by
  obtain ⟨r,x,i₀,hrdef,hxdef,hr,hr2,hx,hx1,hlevels,hrec,h₀,hcycle⟩ :=
    primitive_cyclic_scalar_data k e hp hzero hone
  refine ⟨r,x,i₀,hrdef,hxdef,hr,hr2,hx,hx1,hlevels,hrec,h₀,?_⟩
  intro M hfactor τ htr hf hτ hnormal P hP hmatch
  have hc : Function.Injective (fun n : Fin (Fintype.card (Fin k)) =>
      (((finRotate k).symm).symm^(n:ℕ)) i₀) := by
    rw [Fintype.card_fin,Equiv.symm_symm]
    exact hcycle
  simpa only [Fintype.card_fin] using
    matched_clock_original_coordinates M hfactor τ htr hf hτ hnormal P hP x (finRotate k).symm e r hr
      hx hx1 hlevels hrec i₀ h₀ hc hmatch

end SynchronousBinary.ProjectionDifference
