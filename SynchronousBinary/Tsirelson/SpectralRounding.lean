import SynchronousBinary.Tsirelson.SpectralTest
import SynchronousBinary.Tsirelson.RationalQuadratic

/-! Rational approximation of the polynomial and of its ten additional
coefficients. Estimates are uniform in the underlying tracial algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open MeasureTheory QuantumCorrelations
open scoped ComplexOrder
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem rational_polynomial (p : Polynomial ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Polynomial ℚ, ∀ x ∈ Set.Icc (0:ℝ) 4,
      |(q.map (algebraMap ℚ ℝ)).eval x - p.eval x| < ε := by
  induction p using Polynomial.induction_on' generalizing ε with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp (ε/2) (by positivity)
    obtain ⟨b,hb⟩ := hq (ε/2) (by positivity)
    refine ⟨a+b,fun x hx => ?_⟩
    rw [Polynomial.map_add,Polynomial.eval_add,Polynomial.eval_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (ha x hx) (hb x hx)).trans_eq (by ring))
  | monomial n a =>
    have he : 0 < ε / 4^n := by positivity
    obtain ⟨c,hl,hu⟩ := exists_rat_btwn (lt_add_of_pos_right a he)
    refine ⟨Polynomial.monomial n c,fun x hx => ?_⟩
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial]
    change |(c:ℝ) * x^n - a * x^n| < ε
    rw [← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr hl),abs_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (sub_nonneg.mpr hl.le)).trans_lt
      ((lt_div_iff₀ (by positivity : (0:ℝ) < 4^n)).mp (by linarith))

def costLinear (K : Moments (Fin 4)) (b : Fin 4 → ℝ) : Moments (Fin 4) →L[ℝ] ℝ :=
  let e := fun i j : Fin 4 =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i)
  (∑ i, ∑ j, K i j • e i j) + ∑ i, b i • e i i

theorem costLinear_eq (K : Moments (Fin 4)) (b : Fin 4 → ℝ) (z : System) :
    costLinear K b z.1 = cost K b z := by
  have hid (i : Fin 4) := (z.2.isProjection i).isIdempotentElem.eq
  simp only [costLinear, add_apply, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, z.2.moments,
    hid, cost]

theorem rounded_linear (F : Moments (Fin 4) →L[ℝ] ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : UpperEntry (Fin 4) → ℚ, ∀ z : System,
      F z.1 ≤ rationalScore c z.1 ∧ rationalScore c z.1 ≤ F z.1 + ε := by
  obtain ⟨a,ha⟩ := upperEntry_expansion F
  let N : ℝ := Fintype.card (UpperEntry (Fin 4))
  let δ := ε / (N+1)
  have hN : 0 < N+1 := by unfold N; positivity
  have hδ : 0 < δ := div_pos hε hN
  have hn : N*δ ≤ ε := by
    have h : δ*(N+1) = ε := div_mul_cancel₀ ε hN.ne'
    linarith
  choose c hc using fun i => exists_rat_btwn (lt_add_of_pos_right (a i) hδ)
  refine ⟨c,fun z => ?_⟩
  have hm := matrixApproximable_admissible _ (E_four z.1 ⟨z.2⟩)
  rw [ha _ hm.1,rationalScore_apply]
  refine ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (hc i).1.le (hm.2.1 _ _),?_⟩
  calc
    _ ≤ ∑ e : UpperEntry (Fin 4), (a e * z.1 e.val.1 e.val.2 + δ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have he : z.1 e.val.1 e.val.2 ≤ 1 := by
        linarith [hm.2.2.1 e.val.1 e.val.2, hm.2.2.2 e.val.1 e.val.1]
      have h1 := mul_le_mul_of_nonneg_right (hc e).2.le (hm.2.1 e.val.1 e.val.2)
      have h2 := mul_le_mul_of_nonneg_left he hδ.le
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_right (by simpa [N] using hn) _

def test (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) (z : System) : ℝ :=
  (∫ x, (q.map (algebraMap ℚ ℝ)).eval (x:ℝ) ∂law z) + rationalScore c z.1

theorem rational_polynomial_gap {K : Moments (Fin 4)} (hn : ¬ ReflectionTransfer K) :
    ∃ (z : System) (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) (δ : ℝ),
      0 < δ ∧ ∀ w ∈ matrixLimits, test q c z + δ < test q c w := by
  obtain ⟨z,p,a,ε,hε,hgap⟩ := real_polynomial_gap hn
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq⟩ := rational_polynomial p δ hd
  obtain ⟨c,hc⟩ := rounded_linear (a • costLinear K (cancelField K)) δ hd
  have he (t : System) : realTest p a K t - δ ≤ test q c t ∧
      test q c t ≤ realTest p a K t + 2*δ := by
    have h := hc t
    simp only [smul_apply,smul_eq_mul,costLinear_eq] at h
    have h' := abs_le.mp (approximate_integral (fun x => p.eval x) p.continuous _ hq t)
    unfold realTest test
    constructor <;> linarith
  refine ⟨z,q,c,δ,hd,fun w hw => ?_⟩
  have : 4 * δ = ε := by unfold δ; ring
  linarith only [this,(he z).2,(he w).1,hgap w hw]

end SynchronousBinary.Tsirelson.Band
