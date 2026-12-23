import SynchronousBinary.Eight.Words.IntervalWordApproximableCompetitor
import SynchronousBinary.Eight.Words.IntervalWordSeparationParameters
import SynchronousBinary.Shared.Projections.POVMMomentSeparation

/-! The eight-projection contradiction for a matrix-nonapproximable POVM.
All competitor structure and its separating-functional upper bound are constructed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open MatrixAnalysis HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder CStarAlgebra

theorem nonapproximable_povm_eight_encoding {m : ℕ} (hm : 0<m)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (T : Fin m → N.toStarSubalgebra) (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=1)
    (hnot : ¬MatrixPOVMApproximable (fun i j => (ρ (T i*T j)).re)) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (t : ℝ),
      (∀ i, IsStarProjection (cycleEight hm S p R N (povmBlockProjection T) t i)) ∧
      ¬MatrixApproximable (fun i j =>
        (1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N) ρ
          (cycleEight hm S p R N (povmBlockProjection T) t i*
            cycleEight hm S p R N (povmBlockProjection T) t j)).re) := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨Q,β,Δ,hQ,hΔ,hobj,hupper,_,_⟩ := exists_symmetric_povm_separator
    (fun i j => (ρ (T i*T j)).re) (fun i j => congrArg Complex.re (hρtr _ _)) hnot
  obtain ⟨S,p,c₀,α,R,t,_,hS,_,_,hα,_,_,_,ht,hsmall,herror⟩ :=
    exists_cycle_separation_word m hm Q hQ Δ hΔ
  have hS2 (l : ℕ) (hl : l∈S) : 2≤l := by have := hS l hl; omega
  let g₀ := povmBlockProjection T
  have hg₀ : IsStarProjection g₀ := povmBlockProjection_isProjection T hT hs
  have ht₀ : (∑ j, ρ (g₀ j j))=1 := povmBlockProjection_trace ρ hρ T hT hs
  refine ⟨S,p,R,t,cycleEight_isProjection hm S p hS2 R N g₀ hg₀ t,?_⟩
  intro happrox
  obtain ⟨K,hK,hI,hC,L,σ,g,hσ,hσtr,hg,hgt,happ,hcompare⟩ :=
    cycle_approximable_eight_competitor hm S p hS2 R N ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall happrox
  have hsep : β+Δ≤∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g₀ j l)*g₀ j l)).re)^2 := by
    dsimp only [g₀]
    simp_rw [positive_trace_twoNorm_sq,povmBlockProjection_pairing ρ hρtr T hT]
    exact le_of_eq hobj.symm
  have hcomp : (∑ j, ∑ l, Q j l*(Real.sqrt (σ (star (g j l)*g j l)).re)^2)≤β := by
    simp_rw [positive_trace_twoNorm_sq]
    exact hupper _ happ
  have hbound := cycle_encoded_gap_obstruction hm S p hS2 Q c₀ α β Δ hα.le R t
    N L ρ σ hρ hσ hρtr hσtr g₀ g hg₀ hg ht₀ hgt hsep hcomp hcompare
  exact (not_le_of_gt herror) hbound

end SynchronousBinary.IntervalWord
