import SynchronousBinary.Eight.Words.IntervalWordClockData
import SynchronousBinary.Eight.Clocks.MatchedClockOriginalCoordinates

/-! Raw six-projection moments force the exact clock coordinates of the
constructed interval word, including its prescribed normalization and origin. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
namespace SynchronousBinary.IntervalWord
open scoped ComplexOrder
open VonNeumannFactor

theorem cycle_clock_rigidity {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace (cycleClock S p R i*cycleClock S p R j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        (∀ a, τ a=1/(2*(word m S p R).length:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        (∀ a : Fin 6, Φ (P a)=(fun i j => cycleClock S p R a i j • (1:N.toStarSubalgebra))) := by
  obtain ⟨hr,_,hx,hx1,hinj,hrec,h₀,hcycle⟩ := cycle_clock_data hm S p hS R
  have h := ProjectionDifference.matched_clock_original_coordinates M hfactor τ htr hf hτ hnormal P hP
    (cycleLevel S p R) (finRotate ((word m S p R).length-1+1)).symm (cycleDigit S p R)
    (1/BinaryWord.periodicFraction (word m S p R)) hr hx hx1 hinj
    (by simpa only [Equiv.symm_symm] using hrec) (cycleOrigin S p R) h₀
    (by
      change Function.Injective (fun n : Fin (Fintype.card (Cycle S p R)) =>
        (finRotate ((word m S p R).length-1+1)^(n:ℕ)) (cycleOrigin S p R))
      rw [show Fintype.card (Cycle S p R)=(word m S p R).length-1+1 from Fintype.card_fin _]
      exact hcycle) hmatch
  have hc : Fintype.card (Cycle S p R)=(word m S p R).length :=
    (Fintype.card_fin _).trans (cycle_length hm S p R)
  simpa only [hc,cycleClock] using h

end SynchronousBinary.IntervalWord
