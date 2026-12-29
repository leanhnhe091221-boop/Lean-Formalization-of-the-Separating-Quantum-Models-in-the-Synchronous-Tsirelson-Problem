import SynchronousBinary.Tsirelson.GapIndependentSelection
import SynchronousBinary.Tsirelson.PermuteReal

/-! The Galois action transports the one independent choice of gaps to
every choice, even when the base root changes. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter

theorem eventual_all_independent_gaps :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ e : Fin n → ℝ, (∀ k : ℕ, (∑ i, e i ^ (k+1)) =
        fieldMoment Fin.val (ι := Fin n) n (pad8 x) k) →
      Permute.RealFull e →
      ∀ g : Option (Fin 8) → Fin n, Function.Injective g →
        AlgebraicIndependent ℚ (fun j => e (g (some j)) - e (g none)) := by
  filter_upwards [eventual_independent_gaps] with n h
  intro x hx e he hp g hg
  obtain ⟨f,hf,ha⟩ := h x hx e he
  exact hp.gaps hf hg ha

end SynchronousBinary.Tsirelson.AppendixA
