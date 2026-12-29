import SynchronousBinary.Tsirelson.ArithmeticSamples

/-! On a positive arithmetic line the signs of the two coefficients
stabilize. This permits using the normalized signed pair as coordinates
without dividing by a coefficient before passing to a line. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial Filter Topology
set_option maxHeartbeats 650000

namespace RealPowerData

variable {D : ℕ} {x : ℕ → ℂ} {u v : ℕ → ℝ}

theorem divide_first (hp : RealPowerData D x (fun n => ![u n, v n])) (r : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, u n * r n = v n) :
    RealPowerData D x (fun n => ![(1:ℝ),r n]) := by
  obtain ⟨A,η,L,hA,h⟩ := hp
  refine ⟨A,η,fun n => L n * u n,hA,?_⟩
  filter_upwards [h,hr] with n hn he
  intro i
  rw [← hn]
  fin_cases i
  · simp
  · change L n * (u n : ℂ) * (r n : ℂ) = L n * (v n : ℂ)
    rw [mul_assoc,← Complex.ofReal_mul,he]

theorem negate_second (hp : RealPowerData D x (fun n => ![u n, v n])) :
    RealPowerData D x (fun n => ![u n, -v n]) := by
  obtain ⟨A,η,L,hA,h⟩ := hp
  let B : Matrix (Fin 2) (Fin D) ℚ[X] :=
    Matrix.of fun j i => if j = 0 then A j i else - A j i
  have hb : (B.submatrix id η).det = -(A.submatrix id η).det := by
    simp [Matrix.det_fin_two,B]
    ring
  refine ⟨B,η,L,by rw [hb]; exact neg_ne_zero.mpr hA,?_⟩
  filter_upwards [h] with n hn
  intro i
  fin_cases i
  · exact hn 0
  · simpa [B,Finset.sum_neg_distrib] using congrArg Neg.neg (hn 1)

end RealPowerData


namespace GapChart

variable {κ : Type*} {T : GapChart κ} {i j : Fin 8} {E : GapPolynomial}
  {D : ℕ} {x : SampleFunction ℂ}

theorem signed_lines (T : GapChart κ) :
    GenericLines T (fun a d c => ∀ᶠ n in atTop, signedGaps (T.coeff a d c n)) := by
  refine ⟨1,one_ne_zero,fun a _ => ⟨1,one_ne_zero,?_⟩⟩
  intro d c hc hd _ hz
  have hu := T.isOpen.mem_nhds hz
  have ht := tendsto_lineGaps a d hd c
  have hm := (T.mcont.continuousAt hu).tendsto.comp ht
  have hr := (T.rcont.continuousAt hu).tendsto.comp ht
  have hs := T.signs _ hz
  have hQ : signedGaps (fun i => c * limitingCoefficients (limitGaps d c) (T.M (limitGaps d c)) i) :=
    ⟨mul_pos hc hs.1, fun k hk hk' => mul_neg_of_pos_of_neg hc (hs.2 k hk hk')⟩
  have he : ∀ᶠ n in atTop, signedGaps (fun k => T.coeff a d c n k / n) :=
    hQ.eventually (tendsto_squareCoefficients a d hd hc hm hr)
  filter_upwards [he,eventually_gt_atTop 0] with n h hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨by simpa only [zero_mul] using (lt_div_iff₀ hp).mp h.1,fun k hk hk' => by
    simpa only [zero_mul] using (div_lt_iff₀ hp).mp (h.2 k hk hk')⟩


private lemma signed_divide {q : GapVector} (hs : signedGaps q) (hi : i = 0 ∨ i = 1)
    (hj : j = 5 ∨ j = 6) (s : ℝ) :
    q j / s * (|q i| / |q j|) = if i = 0 then -(q i / s) else q i / s := by
  have hn : q j < 0 := hs.2 j (by rcases hj with rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl <;> decide)
  rw [div_mul_eq_mul_div,abs_of_neg hn,div_neg,mul_neg,mul_div_cancel₀ _ hn.ne]
  rcases hi with rfl|rfl
  · rw [if_pos rfl,abs_of_pos hs.1,neg_div]
  · rw [if_neg (by decide),abs_of_neg (hs.2 1 (by decide) (by decide)),neg_neg]

theorem ratio_lines_of_pair (hE : E ≠ 0) (hi : i = 0 ∨ i = 1) (hj : j = 5 ∨ j = 6)
    (h : T.Coordinates E D x (fun p H =>
      ![T.coefficientSample p H j / (selectedVector p H 7),
        T.coefficientSample p H i / (selectedVector p H 7)])) :
    GenericLines T (fun a d c => RatioData D (sampleLine x a d c)
      (fun n => |T.coeff a d c n i|) (fun n => |T.coeff a d c n j|)) := by
  apply ((h.restrict hE).and T.signed_lines).mono
  rintro a d c ⟨hd,hs⟩
  let u (k : Fin 8) (n : ℕ) := T.coeff a d c n k / lineGaps a d c n 7
  change RealPowerData D (sampleLine x a d c) (fun n => ![u j n,u i n]) at hd
  left
  by_cases hi' : i = 0
  · apply hd.negate_second.divide_first
    filter_upwards [hs] with n hn
    exact (signed_divide hn hi hj _).trans (if_pos hi')
  · apply hd.divide_first
    filter_upwards [hs] with n hn
    exact (signed_divide hn hi hj _).trans (if_neg hi')

theorem ratio_lines_of_fraction (hE : E ≠ 0) (hj : j = 5 ∨ j = 6)
    (F : GapFraction (Fin 8))
    (h : ∀ p H, T.sample E p H →
      T.coefficientSample p H i / selectedVector p H 7 =
        F.value p * (T.coefficientSample p H j / selectedVector p H 7)) :
    GenericLines T (fun a d c => RatioData D (sampleLine x a d c)
      (fun n => |T.coeff a d c n i|) (fun n => |T.coeff a d c n j|)) := by
  apply (((GenericLines.samples T hE).and (GenericLines.fraction T F)).and T.signed_lines).mono
  rintro a d c ⟨⟨hs,⟨r,hr⟩⟩,ht⟩
  refine .inr ⟨r,?_⟩
  filter_upwards [hs,ht] with n hn hq
  have hj' : T.coeff a d c n j < 0 := hq.2 j (by rcases hj with rfl|rfl <;> decide)
    (by rcases hj with rfl|rfl <;> decide)
  have hp : 0 < lineGaps a d c n 7 := T.positive _ hn.2.2.2 7
  have he : T.coeff a d c n i / lineGaps a d c n 7 =
      F.value (lengths a d n) * (T.coeff a d c n j / lineGaps a d c n 7) := h _ _ hn
  rw [← mul_div_assoc,div_left_inj' hp.ne'] at he
  rw [← abs_div, ← hr, (div_eq_iff hj'.ne).mpr he]

end GapChart
end SynchronousBinary.Tsirelson.Word
