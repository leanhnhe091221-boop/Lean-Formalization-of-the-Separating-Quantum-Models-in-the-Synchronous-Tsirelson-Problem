import SynchronousBinary.Tsirelson.WeightedOdd
import SynchronousBinary.TracialGNSPositiveNormality
import SynchronousBinary.Tsirelson.Moments

/-! §4. Tracial cycle comparison in the attained form of §4.3. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder
open Weighted MatrixAnalysis Filter

def CycleTransfer {n : ℕ} [NeZero n] (w : Fin n → ℝ) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
    VonNeumannProjection.NormalOnPositive M τ →
    (∀ V, star V * V = (1 : M.toStarSubalgebra) → V * star V = 1) →
    Transfers τ.toLinearMap w

def C : Prop := CycleTransfer (fun _ : Fin 5 => 1)

theorem cycle_from_cstar {n : ℕ} [NeZero n] {w : Fin n → ℝ} (h : CycleTransfer w)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a)) :
    Transfers τ.toLinearMap w := by
  intro X hX
  obtain ⟨M,ν,π,hν,htr,hf,hno,_,hfin,hπ,_⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension τ ht
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := h M ν (hν.trans hu) htr hf hno hfin
    (π ∘ X) (fun i => (hX i).map π)
  refine ⟨d,hd,Y,hY,?_,?_⟩
  · intro i r
    change _ = (τ (X i ^ r)).re
    rw [hl]
    change (ν (π (X i) ^ r)).re = _
    rw [← map_pow,hπ]
  · refine hc.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => w i * z.re)
      ((congrArg ν (map_mul π (X i) (X (i+1))).symm).trans (hπ _))

theorem cycle_odd_weights {n : ℕ} [NeZero n] (hn : Odd n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    CycleTransfer w ↔ CycleTransfer (fun _ : Fin n => 1) := by
  constructor
  · intro h H _ _ _ M τ h1 ht hf hno hfin
    exact (odd_transfer_iff hn τ.toLinearMap w hw).mp (h M τ h1 ht hf hno hfin)
  · intro h H _ _ _ M τ h1 ht hf hno hfin
    exact (odd_transfer_iff hn τ.toLinearMap w hw).mpr (h M τ h1 ht hf hno hfin)

end SynchronousBinary.Tsirelson
