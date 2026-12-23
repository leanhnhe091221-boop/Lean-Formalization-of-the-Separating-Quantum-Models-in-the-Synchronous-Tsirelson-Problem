import SynchronousBinary.Reference.Models.ReferenceQuantumTripleMeasurement
import SynchronousBinary.Shared.Correlations.CommutingStrategyWords

/-! Marginals and vector consistency of the row spectral projections. -/
noncomputable section
namespace SynchronousBinary.Quantum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ProjectiveMeasurement.isProjection {O : Type*} [Fintype O]
    (P : ProjectiveMeasurement H O) (a : O) : IsStarProjection (P.proj a) :=
  ⟨P.idempotent a, P.selfAdjoint a⟩

theorem bitProjection_mirror (U V : H →L[ℂ] H) (Ω : H) (h : U Ω = V Ω)
    (a : ZMod 2) : bitProjection U a Ω = bitProjection V a Ω := by
  simp only [bitProjection, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    one_apply_eq_self, h]

theorem mirror_mul (L₁ L₂ R₁ R₂ : H →L[ℂ] H) (Ω : H)
    (hc : Commute L₁ R₂) (hr : Commute R₁ R₂)
    (h₁ : L₁ Ω = R₁ Ω) (h₂ : L₂ Ω = R₂ Ω) :
    (L₁ * L₂) Ω = (R₁ * R₂) Ω := by
  calc
    _ = L₁ (R₂ Ω) := congrArg L₁ h₂
    _ = R₂ (L₁ Ω) := congrArg (fun T : H →L[ℂ] H => T Ω) hc.eq
    _ = R₂ (R₁ Ω) := congrArg R₂ h₁
    _ = _ := congrArg (fun T : H →L[ℂ] H => T Ω) hr.eq.symm

theorem tripleMeasurement_mirror (U V : Fin 3 → H →L[ℂ] H)
    (hsU : ∀ i, IsSelfAdjoint (U i)) (hqU : ∀ i, U i * U i = 1)
    (hcU : ∀ i j, Commute (U i) (U j))
    (hsV : ∀ i, IsSelfAdjoint (V i)) (hqV : ∀ i, V i * V i = 1)
    (hcV : ∀ i j, Commute (V i) (V j))
    (hcross : ∀ i j, Commute (U i) (V j)) (Ω : H) (hm : ∀ i, U i Ω = V i Ω)
    (a : Fin 3 → ZMod 2) :
    (tripleMeasurement U hsU hqU hcU).proj a Ω =
      (tripleMeasurement V hsV hqV hcV).proj a Ω := by
  let L (i : Fin 3) := bitProjection (U i) (a i)
  let R (i : Fin 3) := bitProjection (V i) (a i)
  have hx i j : Commute (L i) (R j) := bitProjections_commute _ _ (hcross i j) _ _
  have hr i j : Commute (R i) (R j) := bitProjections_commute _ _ (hcV i j) _ _
  have hv i : L i Ω = R i Ω := bitProjection_mirror _ _ Ω (hm i) _
  exact mirror_mul (L 0 * L 1) (L 2) (R 0 * R 1) (R 2) Ω
    ((hx 0 2).mul_left (hx 1 2)) ((hr 0 2).mul_left (hr 1 2))
    (mirror_mul _ _ _ _ Ω (hx 0 1) (hr 0 1) (hv 0) (hv 1)) (hv 2)

theorem tripleMeasurement_negative_marginal (U : Fin 3 → H →L[ℂ] H)
    (hs : ∀ i, IsSelfAdjoint (U i)) (hq : ∀ i, U i * U i = 1)
    (hc : ∀ i j, Commute (U i) (U j)) (i : Fin 3) :
    bitProjection (U i) 1 =
      ∑ a : Fin 3 → ZMod 2, if a i = 1 then (tripleMeasurement U hs hq hc).proj a else 0 := by
  let P := tripleMeasurement U hs hq hc
  have he (a : Fin 3 → ZMod 2) :
      bitProjection (U i) 1 * P.proj a = if a i = 1 then P.proj a else 0 := by
    have h := tripleMeasurement_eigen U hs hq hc a i
    change U i * P.proj a = bitSign (a i) • P.proj a at h
    rcases bit_cases (a i) with ha | ha <;>
      simp [bitProjection, bitSign_one, smul_mul_assoc, add_mul, h, ha,
        bitSign_zero, bitSign_one, smul_smul] <;> module
  calc
    _ = bitProjection (U i) 1 * (∑ a, P.proj a) := by rw [P.complete, mul_one]
    _ = _ := by simp only [Finset.mul_sum, he]; rfl

theorem synchronous_table_of_mirror {ι : Type*}
    (E F : ι → H →L[ℂ] H) (Ω : H)
    (hE : ∀ i, IsStarProjection (E i)) (hm : ∀ i, E i Ω = F i Ω) :
    ∀ i a b, a ≠ b → CommutingStrategy.table E F Ω i i a b = 0 := by
  intro i a b hab
  have hi : E i (E i Ω) = E i Ω :=
    congrArg (fun T : H →L[ℂ] H => T Ω) (hE i).isIdempotentElem.eq
  cases a <;> cases b <;> try contradiction
  all_goals simp [CommutingStrategy.table, CommutingStrategy.outcome,
    mul_apply_eq_comp, ← hm i, hi]

end SynchronousBinary.Quantum
