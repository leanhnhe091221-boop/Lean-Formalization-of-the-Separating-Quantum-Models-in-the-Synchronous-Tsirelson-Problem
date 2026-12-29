import SynchronousBinary.Tsirelson.GapIndependentRoots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Appendix A.1. Recover the differential statement from algebraic
independence for arbitrary differentiable local root branches. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology Branch
set_option maxHeartbeats 1200000

theorem independent_gap_jacobian {d : ℕ} (hd : d ≠ 0)
    {x : Fin 8 → ℝ} (hx : AlgebraicIndependent ℚ x)
    {r : (Fin 8 → ℝ) → Fin d → ℝ} (hr : DifferentiableAt ℝ r x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ i, (fieldK (Fin.val : Fin d → ℕ) d (pad8 y)).charpoly.eval (r y i) = 0)
    (f : Option (Fin 8) → Fin d)
    (hi : AlgebraicIndependent ℚ (fun j => r x (f (some j)) - r x (f none))) :
    Function.Injective (fderiv ℝ (fun y j => r y (f (some j)) - r y (f none)) x) := by
  let z := fun y j => r y (f (some j)) - r y (f none)
  have hz : DifferentiableAt ℝ z x := differentiableAt_pi.mpr fun j =>
    (differentiableAt_pi.mp hr (f (some j))).sub (differentiableAt_pi.mp hr (f none))
  suffices hker : ∀ v, fderiv ℝ z x v = 0 → v = 0 by
    intro u v huv
    exact sub_eq_zero.mp (hker (u-v) (by rw [map_sub,sub_eq_zero]; exact huv))
  intro v hv
  let γ : ℝ → Fin 8 → ℝ := fun t => x + t • v
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hδ := hz.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  rw [hv] at hδ
  let Y : Fin 8 → G := fun j => (fun t => z (γ t) j : ℝ → ℝ)
  have hj (j : Fin 8) : Jet (Y j) (z x j) 0 := by
    refine ⟨fun t => z (γ t) j,rfl,by simp only [h0],?_⟩
    exact hasDerivAt_pi.mp hδ j
  let K := IntermediateField.adjoin ℚ (Set.range (vars γ))
  have halg (i : Fin d) : IsAlgebraic K ((fun t => r (γ t) i : ℝ → ℝ) : G) := by
    refine along_field hd (Fin.val : Fin d → ℕ) γ hγ.continuousAt (by rw [h0]; exact hx)
      (fun t => r (γ t) i) ?_
    have ht : Tendsto γ (𝓝 0) (𝓝 x) := by simpa only [h0] using hγ.continuousAt.tendsto
    exact (ht.eventually hp).mono fun _ h => h i
  have hy (j) : IsAlgebraic K (Y j) :=
    (halg (f (some j))).sub (halg (f none))
  have hrev := reverse_algebraic (x := vars γ) (Jet.independent hj hi) hy
  ext i
  have hxi : Jet (vars γ i) (x i) (v i) :=
    ⟨fun t => γ t i,rfl,by simp only [h0],hasDerivAt_pi.mp hγ i⟩
  exact hxi.flat_of_algebraic (Jet.flat_field hj hi) (hrev i)

end SynchronousBinary.Tsirelson.AppendixA
