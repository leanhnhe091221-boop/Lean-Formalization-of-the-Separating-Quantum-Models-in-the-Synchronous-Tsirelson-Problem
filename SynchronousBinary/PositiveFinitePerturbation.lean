import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary
open Filter
open scoped Topology

theorem exists_positive_finite_perturbation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : κ → ℝ) (hb : ∀ l, 0<b l) (c : ι → κ → ℝ) :
    ∃ θ : ℝ, 0<θ ∧ ∀ i l, 0<b l+θ*c i l := by
  have h (i : ι) (l : κ) : ∀ᶠ θ : ℝ in 𝓝 0, 0<b l+θ*c i l := by
    have ht : Tendsto (fun θ : ℝ => b l+θ*c i l) (𝓝 0) (𝓝 (b l)) := by
      simpa using (tendsto_const_nhds (x := b l)).add
        ((tendsto_id : Tendsto (fun θ : ℝ => θ) (𝓝 0) (𝓝 0)).mul_const (c i l))
    exact ht.eventually (lt_mem_nhds (hb l))
  have hall : ∀ᶠ θ : ℝ in 𝓝 0, ∀ i l, 0<b l+θ*c i l := by
    simpa only [eventually_all] using h
  have hright : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ i l, 0<b l+θ*c i l :=
    hall.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0<θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, hp⟩ := (hpos.and hright).exists
  exact ⟨θ, hθ, hp⟩

end SynchronousBinary
