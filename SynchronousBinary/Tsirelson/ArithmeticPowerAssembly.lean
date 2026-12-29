import SynchronousBinary.Tsirelson.ArithmeticPowerSource
import SynchronousBinary.Tsirelson.GapIndependentPair
import SynchronousBinary.Tsirelson.ArithmeticCoordinates

/-! A common exceptional locus for the equation and the three coordinate tests. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart
open Finset
variable {κ : Type*} {T : GapChart κ} {z : GapVector}
variable {E F : GapPolynomial} {D : ℕ} {x : SampleFunction ℂ}

private theorem left_sample {p H} (h : T.sample (E * F) p H) : T.sample E p H := by
  obtain ⟨hp,hH,hn,hu⟩ := h
  rw [map_mul] at hn
  exact ⟨hp,hH,(mul_ne_zero_iff.mp hn).1,hu⟩

private theorem right_sample {p H} (h : T.sample (E * F) p H) : T.sample F p H := by
  obtain ⟨hp,hH,hn,hu⟩ := h
  rw [map_mul] at hn
  exact ⟨hp,hH,(mul_ne_zero_iff.mp hn).2,hu⟩

private theorem tighten {J : Type*} [Fintype J] [DecidableEq J] {v : SampleFunction (J → ℝ)}
    (h : T.Coordinates E D x v) (hf : ∀ p H, T.sample F p H → T.sample E p H) :
    T.Coordinates F D x v := by
  obtain ⟨A,η,L,hA,hv⟩ := h
  exact ⟨A,η,L,hA,fun p H hs => hv p H (hf p H hs)⟩

variable [Fintype κ] [DecidableEq κ] [Nonempty κ]

private theorem tighten_unused (h : T.UnusedCoordinates E D x)
    (hf : ∀ p H, T.sample F p H → T.sample E p H) :
    T.UnusedCoordinates F D x := by
  rcases h with h | ⟨j,B,hj,hB⟩
  · exact .inl (tighten h hf)
  · exact .inr ⟨j,B,tighten hj hf,fun p H hs => hB p H (hf p H hs)⟩

namespace PowerSource

private theorem unused_data (B : T.PowerSource z) (hz : z ∈ T.U) (g : T.GenericInput z) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ T.UnusedCoordinates E B.degree B.primitive := by
  rcases dichotomy_unused _ _ g.unused_equal with h | ⟨⟨j,hj⟩,hs⟩
  · obtain ⟨E,hE,hv⟩ := B.augmented h
    exact ⟨E,hE,.inl hv⟩
  obtain ⟨E,hE,hv⟩ := B.omitted j hj
  let u := (∑ j, T.unused z j) * ∏ k, (z k)⁻¹
  have hu : u ∈ parameterField (invGaps z) :=
    (parameterField (invGaps z)).mul_mem hs
      ((parameterField (invGaps z)).prod_mem fun i _ => (parameterEmbedding (invGaps z) i).property)
  have hpos : 0 < u := mul_pos
    (sum_pos (fun i _ => T.unused_pos z hz i) univ_nonempty)
    (prod_pos fun i _ => inv_pos.mpr (T.positive z hz i))
  obtain ⟨P,Q,hcop,hQ,hP⟩ := parameter_reduced_fraction (invGaps z) u hu
  have nq : Q ≠ 0 := fun h => hQ (by rw [h,map_zero])
  have np : P ≠ 0 := fun h => mul_ne_zero hpos.ne' hQ (by rw [← hP,h,map_zero])
  rw [mul_comm] at hP
  let A : GapFraction (Fin 8) := ⟨P,Q,np,hcop,g.unused_degree nq hP⟩
  obtain ⟨F,hF,hf⟩ := B.sum_fraction A hQ hP
  exact ⟨E*F,mul_ne_zero hE hF,.inr ⟨j,A,tighten hv (fun _ _ => left_sample),
    fun _ _ h => hf _ _ (right_sample h)⟩⟩

private theorem pair_data (B : T.PowerSource z) (hz : z ∈ T.U) (g : T.GenericInput z)
    (i j : Fin 8) (hi : i = 0 ∨ i = 1) (hj : j = 5 ∨ j = 6) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ T.RatioCoordinates E B.degree B.primitive i j := by
  have hij : i ≠ j := by rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  have hi7 : i ≠ 7 := by rcases hi with rfl|rfl <;> decide
  have hj7 : j ≠ 7 := by rcases hj with rfl|rfl <;> decide
  have hj' := g.coeff_ne hj7
  have hz' := (T.positive z hz 7).ne'
  rcases independent_pair (invGaps z) (v := T.genericCoefficient z i / z 7)
    (div_ne_zero hj' hz') with h|h
  · obtain ⟨E,hE,hv⟩ := B.pair i j h
    exact ⟨E,hE,.of_pair hi hj hv⟩
  rw [div_div_div_cancel_right₀ hz'] at h
  obtain ⟨P,Q,hcop,hQ,hP⟩ := parameter_reduced_fraction (invGaps z) _ h
  have nq : Q ≠ 0 := fun e => hQ (by rw [e,map_zero])
  have np : P ≠ 0 := fun e => mul_ne_zero (div_ne_zero (g.coeff_ne hi7) hj') hQ
    (by rw [← hP,e,map_zero])
  have he : evReal (invGaps z) P * T.genericCoefficient z j =
      evReal (invGaps z) Q * T.genericCoefficient z i := by
    rw [hP,mul_comm (_ / _),mul_assoc,div_mul_cancel₀ _ hj']
  let A : GapFraction (Fin 8) := ⟨P,Q,np,hcop,g.ratio_degree hij hi7 hj7 np nq he⟩
  obtain ⟨E,hE,hv⟩ := B.pair_fraction i j A hQ he
  exact ⟨E,hE,.of_fraction hi hj A hv⟩

/-- The same length vector and primitive root serve all three tests. -/
theorem algebraic_data (B : T.PowerSource z) (hz : z ∈ T.U) (g : T.GenericInput z) :
    Nonempty T.AlgebraicData := by
  obtain ⟨E,hE,he⟩ := B.equation
  obtain ⟨F,hF,hf⟩ := B.unused_data hz g
  obtain ⟨G,hG,hg⟩ := B.pair_data hz g 0 6 (.inl rfl) (.inr rfl)
  obtain ⟨K,hK,hk⟩ := B.pair_data hz g 1 5 (.inr rfl) (.inl rfl)
  exact ⟨⟨B.degree,B.family,(E*F)*(G*K),mul_ne_zero (mul_ne_zero hE hF) (mul_ne_zero hG hK),
    B.primitive,fun _ _ h => he _ _ (left_sample (left_sample h)),
    tighten_unused hf (fun _ _ h => right_sample (left_sample h)),
    hg.mono (fun _ _ h => left_sample (right_sample h)),
    hk.mono (fun _ _ h => right_sample (right_sample h))⟩⟩

end PowerSource
end SynchronousBinary.Tsirelson.Word.GapChart
