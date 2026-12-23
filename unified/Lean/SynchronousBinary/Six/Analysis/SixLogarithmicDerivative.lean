import SynchronousBinary.Six.Analysis.SixOperatorPotential
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Cyclic differentiation of the logarithmic trace series on the open unit
ball. No commutation between the path and its derivative is required. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set Filter Finset
open scoped Topology
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
def cumulant (τ : A →L[ℝ] ℝ) (v : A) := ∑' n : ℕ,τ (v^(n+1))/((n:ℝ)+1)

omit [Nontrivial A] in
private lemma mode_deriv (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) {v : ℝ→A} {x : ℝ} {w : A} (dv : HasDerivAt v w x) (n : ℕ) :
    HasDerivAt (fun t=>τ (v t^(n+1))/((n:ℝ)+1)) (τ (v x^n*w)) x := by
  have h := (τ.hasFDerivAt.comp_hasDerivAt x (dv.pow' (n+1))).div_const ((n:ℝ)+1)
  have id (i : ℕ) (hi : i∈range (n+1)) : τ (v x^(n-i)*w*v x^i)=τ (v x^n*w) := by
    rw [cyc _ (v x^i),←mul_assoc,←pow_add,show i+(n-i)=n by have := mem_range.mp hi; omega]
  simp only [Nat.pred_succ,map_sum,sum_congr rfl id,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1≠0)] at h
  exact h

theorem cumulant_deriv (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (v w : ℝ→A) {U : Set ℝ} (uo : IsOpen U) (up : IsPreconnected U)
    (dv : ∀ x∈U,HasDerivAt v (w x) x) {r B : ℝ} (r0 : 0≤r) (r1 : r<1) (val : ∀ x∈U,‖v x‖≤r) (der : ∀ x∈U,‖w x‖≤B) {x : ℝ} (hx : x∈U) :
    HasDerivAt (fun t=>cumulant τ (v t)) (τ (Ring.inverse (1-v x)*w x)) x := by
  have geo := summable_geometric_of_lt_one r0 r1
  have e₁ (n : ℕ) (y : ℝ) (hy : y∈U) : ‖τ (v y^n*w y)‖≤‖τ‖*(r^n*B) :=
    (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans (mul_le_mul ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (val y hy) _)) (der _ hy) (norm_nonneg _) (pow_nonneg r0 _))) (norm_nonneg _))
  have sm : Summable (fun n : ℕ=>τ (v x^(n+1))/((n:ℝ)+1)) := by
    apply (geo.mul_left ‖τ‖).of_norm_bounded; intro n; rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
    apply (div_le_self (abs_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) n])).trans
    apply (τ.le_opNorm _).trans; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) (val x hx) _).trans (pow_le_pow_of_le_one r0 r1.le (Nat.le_succ n)))
  have h := hasDerivAt_tsum_of_isPreconnected ((geo.mul_right B).mul_left ‖τ‖) uo up (fun n y hy=>mode_deriv τ cyc (dv y hy) n) e₁ hx sm hx
  have sum := ((hasSum_geom_series_inverse (v x) ((val x hx).trans_lt r1)).mul_right (w x)).mapL τ
  rwa [sum.tsum_eq] at h

end SynchronousBinary.Six.Path.LogTrace
