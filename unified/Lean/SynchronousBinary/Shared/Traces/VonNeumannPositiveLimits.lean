import SynchronousBinary.Shared.Traces.PositiveOperatorStrongOrder
import SynchronousBinary.Shared.Traces.VectorTraceDefinitions

/-! Bounded increasing positive operators have their strong supremum inside the given
concrete von Neumann algebra, by commutation with its commutant. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_of_strong_limit (M : VonNeumannAlgebra H) {ι : Type*} {l : Filter ι} [l.NeBot]
    (T : ι → H →L[ℂ] H) (hT : ∀ i, T i∈M) (S : H →L[ℂ] H)
    (hl : ∀ x, Tendsto (fun i => T i x) l (𝓝 (S x))) : S∈M := by
  rw [←M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro R hR
  apply ContinuousLinearMap.ext
  intro x
  have he : (fun i => R (T i x))=(fun i => T i (R x)) := by
    funext i
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hR (T i) (hT i)
    exact (congrArg (fun U : H →L[ℂ] H => U x) hc).symm
  have hr := R.continuous.continuousAt.tendsto.comp (hl x)
  change Tendsto (fun i => R (T i x)) l (𝓝 (R (S x))) at hr
  rw [he] at hr
  exact tendsto_nhds_unique hr (hl (R x))

theorem bounded_positive_strong_supremum (M : VonNeumannAlgebra H)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (T : ι → M.toStarSubalgebra) (hT : ∀ i, 0≤T i) (hm : Monotone T)
    (C : ℝ) (hC : 0≤C) (hb : ∀ i, ‖T i‖≤C) :
    ∃ S : M.toStarSubalgebra, 0≤S ∧ IsLUB (Set.range T) S ∧
      ∀ x, Tendsto (fun i => (T i : H →L[ℂ] H) x) atTop (𝓝 ((S : H →L[ℂ] H) x)) := by
  obtain ⟨S,hS,hL,hl⟩ := PositiveOperator.bounded_monotone_strong_supremum
    (fun i => (T i : H →L[ℂ] H)) hT hm C hC hb
  have hmem := mem_of_strong_limit M (fun i => (T i : H →L[ℂ] H)) (fun i => (T i).property) S hl
  refine ⟨⟨S,hmem⟩,hS,⟨?_,?_⟩,hl⟩
  · rintro _ ⟨i,rfl⟩
    exact hL.1 ⟨i,rfl⟩
  · intro U hU
    exact hL.2 (fun _ ⟨i,hi⟩ => hi ▸ hU ⟨i,rfl⟩)

end SynchronousBinary.VonNeumannProjection
