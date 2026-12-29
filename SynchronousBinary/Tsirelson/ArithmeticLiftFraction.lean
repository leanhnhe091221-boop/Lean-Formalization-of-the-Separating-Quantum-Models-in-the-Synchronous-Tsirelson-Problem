import SynchronousBinary.Tsirelson.ArithmeticTransport
import SynchronousBinary.Tsirelson.GapIndependentSamples
import SynchronousBinary.Tsirelson.PermuteLift

/-! Transfer the reduced fractions without requiring a sign or a
nonvanishing assumption on either square coefficient at every sample. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

variable {κ : Type*} {T : GapChart κ} {z : GapVector}

theorem Lifts.fraction {x y : ℝ} {f g : SampleFunction ℝ}
    (h : T.Lifts z x f) (k : T.Lifts z y g) (hg : T.IsGeneric z)
    (F : GapFraction (Fin 8)) (hQ : evReal (invGaps z) F.denominator ≠ 0)
    (he : evReal (invGaps z) F.numerator * y = evReal (invGaps z) F.denominator * x) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      f p H = F.value p * g p H := by
  obtain ⟨E,hE,hs⟩ := ((param T z F.numerator).mul k).eq_samples
    ((param T z F.denominator).mul h) hg he
  refine ⟨E * F.denominator, mul_ne_zero hE (fun e => hQ (by rw [e,map_zero])),?_⟩
  intro p H hp
  obtain ⟨he',hq⟩ := sample_mul hp
  have hn : (evalAt p F.denominator : ℝ) ≠ 0 := by exact_mod_cast hq.2.2.1
  rw [GapFraction.value,div_mul_eq_mul_div,eq_div_iff hn,mul_comm]
  exact (hs _ _ he').symm

theorem IsGeneric.pair_fraction (hg : T.IsGeneric z) (hz : z ∈ T.U)
    (i j : Fin 8) (F : GapFraction (Fin 8))
    (hQ : evReal (invGaps z) F.denominator ≠ 0)
    (he : evReal (invGaps z) F.numerator * T.genericCoefficient z j =
      evReal (invGaps z) F.denominator * T.genericCoefficient z i) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      T.coefficientSample p H i / (selectedVector p H 7) =
        F.value p * (T.coefficientSample p H j / (selectedVector p H 7)) := by
  apply (lift_coeff hz i).fraction (lift_coeff hz j) hg F hQ
  rw [← mul_div_assoc,← mul_div_assoc,he]

theorem IsGeneric.sum_fraction [Fintype κ] (hg : T.IsGeneric z) (hz : z ∈ T.U)
    (F : GapFraction (Fin 8)) (hQ : evReal (invGaps z) F.denominator ≠ 0)
    (he : evReal (invGaps z) F.numerator = evReal (invGaps z) F.denominator *
      ((∑ j, T.unused z j) * ∏ k, (z k)⁻¹)) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      (∑ i, T.unusedSample p H i) * (∏ i, p i) = F.value p := by
  have hu := Lifts.sum (v := T.unused z) (r := fun j p H => T.unusedSample p H j)
    (lift_unused hz)
  have hp := Lifts.param T z (∏ i : Fin 8, MvPolynomial.X i)
  simp [evReal,evalAt,invGaps] at hp
  rw [Finset.prod_inv_distrib] at he
  obtain ⟨E,hE,h⟩ := (hu.mul hp).fraction (Lifts.one T z) hg F hQ ((mul_one _).trans he)
  exact ⟨E,hE,fun p H hs => by simpa using h p H hs⟩

end SynchronousBinary.Tsirelson.Word.GapChart
