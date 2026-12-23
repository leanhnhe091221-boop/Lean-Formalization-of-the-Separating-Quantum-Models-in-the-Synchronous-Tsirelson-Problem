import SynchronousBinary.Six.Clocks.SixMomentPackets

/-! A genuine resolvent expansion for a finite packet whose operator-valued
moments, not the total variation of its individual coefficients, obey a geometric
bound. This is crucial for a bound uniform in the number of clock round trips. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral.Packet
variable {A : Type*} [CStarAlgebra A]

lemma resolvent_series (P : Packet A) {L r : ℝ} (hP : P.Controlled L) (hr : |r| * L < 1) :
    HasSum (fun k : ℕ => (-r)^k • P.moment k) (P.eval (fun x => (1+r*x)⁻¹)) := by
  have spec (i) : |(-r)*P.delay i| < 1 := by rw [abs_mul,abs_neg]; exact (mul_le_mul_of_nonneg_left (hP.2.1 _) (abs_nonneg _)).trans_lt hr
  have H := hasSum_sum (s := Finset.univ) (fun i _ => (hasSum_geometric_of_abs_lt_one (spec i)).smul_const (P.op i))
  have eq (i) : 1-(-r)*P.delay i = 1+r*P.delay i := by ring
  simpa only [moment,eval,mul_pow,mul_smul,Finset.smul_sum,eq] using H

/-- A cubic norm remainder independent of the coefficient algebra. -/
theorem resolvent_second_order (P : Packet A) {L r : ℝ} (hP : P.Controlled L) (small : |r| * L ≤ 1/2) :
    ‖P.eval (fun x => (1+r*x)⁻¹) - (P.moment 0 - r • P.moment 1 + r^2 • P.moment 2)‖ ≤ 2*(|r| * L)^3 := by
  let w := |r| * L
  have w0 : 0 ≤ w := mul_nonneg (abs_nonneg _) hP.1
  have w1 : w < 1 := lt_of_le_of_lt small (by norm_num)
  let f (k : ℕ) := (-r)^k • P.moment k
  let R := P.eval (fun x => (1+r*x)⁻¹) - (P.moment 0 - r • P.moment 1 + r^2 • P.moment 2)
  have all := resolvent_series P hP w1
  have tail : HasSum (fun n : ℕ => f (n+3)) R := by
    have sum3 : (∑ i ∈ Finset.range 3,f i) = P.moment 0-r • P.moment 1+r^2 • P.moment 2 := by
      simp [f,Finset.sum_range_succ,sub_eq_add_neg]
    simpa only [sum3] using ((hasSum_nat_add_iff' (f := f) 3).mpr all)
  have normbd (n) : ‖f (n+3)‖ ≤ w^3*w^n := by
    change ‖(-r)^(n+3) • P.moment (n+3)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg]
    calc _ ≤ |r|^(n+3)*L^(n+3) := mul_le_mul_of_nonneg_left (hP.2.2 _) (by positivity)
         _ = _ := by rw [← mul_pow,pow_add,mul_comm]
  have geo := (hasSum_geometric_of_lt_one w0 w1).mul_left (w^3)
  have norms := geo.summable.of_nonneg_of_le (fun _ => norm_nonneg _) normbd
  change ‖R‖ ≤ 2*w^3
  rw [← tail.tsum_eq]
  refine (norm_tsum_le_tsum_norm norms).trans ((norms.tsum_le_tsum normbd geo.summable).trans ?_)
  rw [geo.tsum_eq,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg w0 _)
  rw [inv_le_comm₀ (sub_pos.mpr w1) (by norm_num)]
  exact (by change w ≤ 1/2 at small; linarith)

end SynchronousBinary.Six.ClockIntegral.Packet
