import SynchronousBinary.Tsirelson.PermuteChart
import SynchronousBinary.Tsirelson.GapIndependentRelativeField

/-! Generic degree bounds at each algebraically independent point of the
inverse chart. The unused-label identity only needs the root data. The
second identity needs the transformed diagonal and mixed coefficients. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open Matrix Permute Word MvPolynomial
open scoped Classical
set_option maxHeartbeats 1250000

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {M R : GapVector → GapArray}
  (T : InverseChart r f M R x)
  {P Q : MvPolynomial (Fin 8) ℚ} {i j : Fin 8}

theorem realFull (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z) :
    RealFull (r (T.params z)) :=
  (T.good z hz).full (T.independent_params hz hi)

theorem reciprocal_eq (hz : z ∈ T.chart.U) :
    reciprocal (r (T.params z)) f = fun i => (z i)⁻¹ := by
  funext k
  exact congrArg Inv.inv (congrFun (T.right z hz) k)

theorem unused_eq_sum (hf : Function.Injective f) (z : GapVector) :
    unusedSum (r (T.params z)) f = ∑ j, T.chart.unused z j := by
  rw [sum_outside _ f hf,T.unused_eq]
  rfl

theorem unused_degree (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (hn : 40 ≤ n) (hf : Function.Injective f) (hq : Q ≠ 0)
    (he : aeval (fun k => (z k)⁻¹) P = aeval (fun k => (z k)⁻¹) Q *
      ((∑ j, T.chart.unused z j) * ∏ k, (z k)⁻¹)) : 2 ≤ Q.totalDegree := by
  have h := T.good z hz
  have ha := T.independent_params hz hi
  apply (T.realFull hz hi).unused_degree (P := P)
    (by simp only [Rigid.Site,Fintype.card_fin]; omega) (h.scale ha) hf hq
  unfold SumRel
  rw [T.reciprocal_eq hz,T.unused_eq_sum hf,he]
  ring

def CoefficientData (z : GapVector) : Prop :=
  ∃ (m : Rigid.Site n → ℝ) (b : Rigid.Site n → Rigid.Site n → ℝ),
    RatioScale (r (T.params z)) m b ∧ DiagonalOrbit (r (T.params z)) (f none) m ∧
    (∀ i, m (f (some i)) = T.chart.M z i i) ∧
    ∀ i, b (f (some i)) (f (some 7)) = -2*T.chart.M z i 7 - 2*T.chart.R z i 7

def coeffAt (z : GapVector) (i : Fin 8) :=
  limitingCoefficients z (T.chart.M z) i - 2*T.chart.M z i 7 - 2*T.chart.R z i 7

theorem value_eq (hz : z ∈ T.chart.U) {m : Rigid.Site n → ℝ} {b : Rigid.Site n → Rigid.Site n → ℝ}
    (hm : ∀ i, m (f (some i)) = T.chart.M z i i)
    (hb : ∀ i, b (f (some i)) (f (some 7)) = -2*T.chart.M z i 7 - 2*T.chart.R z i 7) :
    (∀ i, limitValue (r (T.params z)) m f i = limitingCoefficients z (T.chart.M z) i) ∧
    ∀ i, squareValue (r (T.params z)) m b f i = T.coeffAt z i := by
  have h (k) : limitValue (r (T.params z)) m f k = limitingCoefficients z (T.chart.M z) k := by
    simp only [limitValue,T.reciprocal_eq hz,hm,limitingCoefficients,div_eq_mul_inv]
  refine ⟨h,fun k => ?_⟩
  rw [squareValue,h,hb,coeffAt]
  ring

theorem coeffAt_ne (hz : z ∈ T.chart.U) (hc : T.CoefficientData z) (hi : i ≠ 7) :
    T.coeffAt z i ≠ 0 := by
  obtain ⟨m,b,hs,_,hm,hb⟩ := hc
  obtain ⟨hL,hC⟩ := T.value_eq hz hm hb
  rw [← hC]
  apply squareValue_ne hs
  rw [hL]
  by_cases h : i = 0
  · rw [h]
    exact (T.chart.signs z hz).1.ne'
  exact ((T.chart.signs z hz).2 i h hi).ne

theorem ratio_degree (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (hn : 40 ≤ n) (hf : Function.Injective f) (hc : T.CoefficientData z)
    (hij : i ≠ j) (hi7 : i ≠ 7) (hj7 : j ≠ 7) (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : aeval (fun k => (z k)⁻¹) P * T.coeffAt z j =
      aeval (fun k => (z k)⁻¹) Q * T.coeffAt z i) : 2 ≤ Q.totalDegree := by
  obtain ⟨m,b,hs,hd,hm,hb⟩ := hc
  obtain ⟨hL,hC⟩ := T.value_eq hz hm hb
  refine (Permute.ratio_degree ?_ hf (T.good z hz).2.1.1 ?_ ?_ hs hd ?_ hij hi7 hj7 hp hq ?_).2
  · simp only [Rigid.Site,Fintype.card_fin]; omega
  · rw [T.reciprocal_eq hz]
    exact independent_reciprocal hi
  · rw [T.reciprocal_eq hz]
    exact fun k => inv_pos.mpr (T.chart.positive z hz k)
  · simp_rw [hL]
    exact T.chart.signs z hz
  · rw [RatioRel,T.reciprocal_eq hz,hC,hC]
    exact he

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
