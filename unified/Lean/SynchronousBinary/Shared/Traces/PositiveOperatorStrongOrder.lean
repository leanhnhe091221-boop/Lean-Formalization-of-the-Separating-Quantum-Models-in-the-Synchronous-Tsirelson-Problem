import SynchronousBinary.Shared.Traces.PositiveOperatorMonotoneConvergence

/-! Positivity is closed under strong limits, and a monotone strong limit is the operator supremum. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.PositiveOperator
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem nonneg_of_strong_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hl : ∀ x, Tendsto (fun i => T i x) l (𝓝 (S x))) (hT : ∀ᶠ i in l, 0≤T i) : 0≤S := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive S).mpr
  apply (ContinuousLinearMap.isPositive_iff_complex S).mpr
  intro x
  have hp : 0 ≤ inner ℂ (S x) x := ge_of_tendsto ((hl x).inner tendsto_const_nhds)
    (hT.mono fun i hi => ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hi).inner_nonneg_left x)
  have hh := Complex.nonneg_iff.mp hp
  refine ⟨?_,hh.1⟩
  apply Complex.ext <;> simp [hh.2]

theorem strong_limit_isLUB {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (T : ι → H →L[ℂ] H) (hm : Monotone T) (S : H →L[ℂ] H)
    (hl : ∀ x, Tendsto (fun i => T i x) atTop (𝓝 (S x))) : IsLUB (Set.range T) S := by
  constructor
  · rintro _ ⟨i,rfl⟩
    apply sub_nonneg.mp
    apply nonneg_of_strong_limit
      (T := fun j => T j-T i) (S := S-T i)
      (fun x => by simpa only [sub_apply] using (hl x).sub tendsto_const_nhds)
    exact (eventually_ge_atTop i).mono fun j hj => sub_nonneg.mpr (hm hj)
  · intro U hU
    apply sub_nonneg.mp
    apply nonneg_of_strong_limit
      (T := fun i => U-T i) (S := U-S)
      (fun x => by simpa only [sub_apply] using tendsto_const_nhds.sub (hl x))
    exact Eventually.of_forall fun i => sub_nonneg.mpr (hU ⟨i,rfl⟩)

theorem bounded_monotone_strong_supremum {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (T : ι → H →L[ℂ] H) (hT : ∀ i, 0≤T i) (hm : Monotone T)
    (C : ℝ) (hC : 0≤C) (hb : ∀ i, ‖T i‖≤C) :
    ∃ S : H →L[ℂ] H, 0≤S ∧ IsLUB (Set.range T) S ∧
      ∀ x, Tendsto (fun i => T i x) atTop (𝓝 (S x)) := by
  obtain ⟨S,hS⟩ := exists_monotone_strong_limit T hT hm C hC hb
  exact ⟨S,nonneg_of_strong_limit hS (Eventually.of_forall hT),strong_limit_isLUB T hm S hS,hS⟩

end SynchronousBinary.PositiveOperator
