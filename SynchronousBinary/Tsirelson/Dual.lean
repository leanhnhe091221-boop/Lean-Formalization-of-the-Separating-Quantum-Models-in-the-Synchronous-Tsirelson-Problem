import SynchronousBinary.Tsirelson.DualEnergy

/-! §16.2, the gap implication. The source and target may live in
different real vector spaces. The extra hypothesis is the coordinatewise
coupling extension: each pair can be reproduced with one coordinate of a
given tuple in a common larger comparison model. This file does not assume
the conclusion about the M-objective, or a spectral theorem for the
comparison models. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Dual

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable (B : Pair V) (C : Pair W) {M : Coeff}

/-- The diagonal terms in the scaled Dirichlet energy are determined by
the individual laws. Only the two cross terms contain the cycle cost. -/
theorem energy_cycle (D : CycleData M) (sym : ∀ x y, B x y = B y x) (X : Ix → V) :
    energy B D.p (scale D.a X) =
    (∑ i, (resistance D.p i)⁻¹ * (D.a i ^ 2 * B (X i) (X i) +
      D.a (i+1) ^ 2 * B (X (i+1)) (X (i+1)))) - 2 * cycle B X := by
  rw [cycle, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hp := resistance_pos D.hp i
  simp only [grad, scale, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, sym (X (i+1)) (X i)]
  field_simp
  rw [← D.products i]
  ring

theorem energy_difference (D : CycleData M) (sym : ∀ x y, B x y = B y x)
    (sym' : ∀ x y, C x y = C y x) (X : Ix → V) (X' : Ix → W)
    (hX : ∀ i, C (X' i) (X' i) = B (X i) (X i)) :
    energy B D.p (scale D.a X) - energy C D.p (scale D.a X') =
      2 * (cycle C X' - cycle B X) := by
  rw [energy_cycle B D sym, energy_cycle C D sym']
  simp_rw [hX]
  ring

/-- The comparison of the two quadratic forms is exact up to the square
of the flux error. A lower bound on the sum of paired coordinates suffices. -/
theorem dual_difference (D : CycleData M) (sym : ∀ x y, B x y = B y x)
    (sym' : ∀ x y, C x y = C y x) (pos' : ∀ x, 0 ≤ C x x)
    (X : Ix → V) (X' Z' : Ix → W)
    (hX : ∀ i, C (X' i) (X' i) = B (X i) (X i))
    (hZ : ∀ i, C (Z' i) (Z' i) =
      B (lap D.p (scale D.a X) i) (lap D.p (scale D.a X) i))
    (h0 : ∑ i, Z' i = 0)
    (hc : (∑ i, B (lap D.p (scale D.a X) i) (scale D.a X i)) ≤
      ∑ i, C (Z' i) (scale D.a X' i)) :
    2 * (cycle C X' - cycle B X) ≤
      score C M Z' - score B M (lap D.p (scale D.a X)) := by
  have hd : score C (diag D.d) Z' = score B (diag D.d) (lap D.p (scale D.a X)) := by
    rw [score_diag, score_diag]
    simp_rw [hZ]
  have hlow := inverse_lower_bound C D sym' pos' Z' (scale D.a X') h0
  rw [lap_pair] at hc
  rw [hd] at hlow
  linarith only [hc, hlow, lap_inverse_energy B D (scale D.a X),
    energy_difference B C D sym sym' X X' hX]

/-- A model supports a trace pairing and an individual law which determines
the second moment. In particular, the laws need not determine mixed moments. -/
structure Model {L : Type} (second : L → ℝ) where
  Space : Type
  [add : AddCommGroup Space]
  [module : Module ℝ Space]
  pairing : Pair Space
  symm : ∀ x y, pairing x y = pairing y x
  pos : ∀ x, 0 ≤ pairing x x
  law : Space → L
  moment : ∀ x, pairing x x = second (law x)

attribute [instance] Model.add Model.module
variable {L : Type} {second : L → ℝ}
variable (S : Model second) (targets : Set (Model second))

/-- Prescribe five laws and the five mixed second moments in an extension.
The copy of the original target is linear and preserves its trace pairing.
The condition is only needed for the fixed input tuple X. -/
def CouplingExtension (X : Ix → S.Space) : Prop :=
  ∀ (Z : Ix → S.Space) (T : Model second), T ∈ targets →
    ∀ Z' : Ix → T.Space, (∀ i, T.law (Z' i) = S.law (Z i)) →
    ∃ U : Model second, U ∈ targets ∧
      ∃ (ι : T.Space →ₗ[ℝ] U.Space) (X' : Ix → U.Space),
        (∀ x y, U.pairing (ι x) (ι y) = T.pairing x y) ∧
        (∀ i, U.law (X' i) = S.law (X i)) ∧
        (∀ i, U.pairing (ι (Z' i)) (X' i) = S.pairing (Z i) (X i))

/-- Lemma 16.2 conditional on the five signs, an input gap, and the
one-coordinate coupling extension in the comparison family. No tracial
maximizer is needed. For the once-counted cycle, the gap doubles. -/
theorem zero_sum_gap (M : Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, diff M i (i+2) < 0) (X : Ix → S.Space)
    (couple : CouplingExtension S targets X)
    {η : ℝ} (hη : 0 < η)
    (gap : ∀ T ∈ targets, ∀ Y : Ix → T.Space, (∀ i, T.law (Y i) = S.law (X i)) →
      cycle S.pairing X + η ≤ cycle T.pairing Y) :
    ∃ Z : Ix → S.Space, (∑ i, Z i) = 0 ∧ 0 < 2 * η ∧
      ∀ T ∈ targets, ∀ Z' : Ix → T.Space, (∀ i, T.law (Z' i) = S.law (Z i)) →
      (∑ i, Z' i) = 0 → score S.pairing M Z + 2 * η ≤ score T.pairing M Z' := by
  obtain ⟨D⟩ := cycle_data M sym signs
  let Z := lap D.p (scale D.a X)
  refine ⟨Z, sum_divergence _, by positivity, ?_⟩
  intro T hT Z' hZ h0
  obtain ⟨U, hu, ι, X', hι, hX, hc⟩ := couple Z T hT Z' hZ
  have h1 (i : Ix) : U.pairing (X' i) (X' i) = S.pairing (X i) (X i) := by
    rw [U.moment, S.moment, hX]
  have h2 (i : Ix) : U.pairing (ι (Z' i)) (ι (Z' i)) = S.pairing (Z i) (Z i) := by
    rw [hι, T.moment, S.moment, hZ]
  have h3 : (∑ i, ι (Z' i)) = 0 := by rw [← map_sum, h0, map_zero]
  have h4 : (∑ i, U.pairing (ι (Z' i)) (scale D.a X' i)) =
      ∑ i, S.pairing (Z i) (scale D.a X i) := by
    simp only [scale, map_smul, hc]
  have hl := dual_difference S.pairing U.pairing D S.symm U.symm U.pos X X'
    (fun i => ι (Z' i)) h1 h2 h3 h4.symm.le
  have h5 : score U.pairing M (fun i => ι (Z' i)) = score T.pairing M Z' := by
    simp only [score, hι]
  rw [h5] at hl
  change score S.pairing M (lap D.p (scale D.a X)) + _ ≤ _
  linarith only [hl, gap U hu X' hX]

end SynchronousBinary.Tsirelson.Dual
