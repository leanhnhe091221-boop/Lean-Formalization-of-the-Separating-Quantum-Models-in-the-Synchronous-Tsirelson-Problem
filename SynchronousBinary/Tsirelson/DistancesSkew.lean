import SynchronousBinary.Tsirelson.DistancesCross

/-! The two bands of the Hessian commutator converge to the skew term
of (15.2) for central modes. They vanish for separated windows. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix Response
open Rigid (Site)
set_option maxHeartbeats 1200000
variable {n : ℕ}

def skewPart (n : ℕ) (z : Param) (X Y : Mat (2*n+1)) :=
  -trace ((z.K n - (z.p • TPhys n + z.q • RPhys n)) *
    bracket (jMat n X) (chainP Y - chainQ Y)) / (2*z.lam)

theorem cross_trace (x y : Site n → ℝ) :
    bPhys n * trace (coupling n * bracket (jMat n (vecMulVec x x))
      (chainP (vecMulVec y y) - chainQ (vecMulVec y y))) =
      2 * ∑ i, ∑ j, upper x y i j := by
  rw [← cross_sum,vel_diag,trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply,mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [bracket,Matrix.sub_apply,mul_diagonal,diagonal_mul,jMat,chainJ,DPhys,of_apply,
    diagonal_apply_eq,vecMulVec_apply,cross]
  rw [mul_comm (x j),← neg_sub (xPhys j),div_neg]
  ring

theorem diagonal_trace_zero (w : Site n → ℝ) (X Y : Mat (2*n+1)) :
    trace (diagonal w * bracket X (chainP Y - chainQ Y)) = 0 := by
  rw [vel_diag,trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [diag_apply,diagonal_mul,bracket,Matrix.sub_apply,mul_diagonal,diagonal_mul,
    mul_comm (X i i),sub_self,mul_zero]

theorem skewPart_eq (z : Param) (x y : Site n → ℝ) :
    skewPart n z (vecMulVec x x) (vecMulVec y y) =
      z.h / ((bPhys n)^2*z.lam) * (∑ i, ∑ j, upper x y i j) / 2 := by
  let b := bPhys n
  have he : z.K n - (z.p • TPhys n + z.q • RPhys n) =
      z.lam • DPhys n - ((z.lam+z.nu)/(2*b)) • (DPhys n * DPhys n) -
       (z.h/(2*b)) • coupling n := by
    unfold Param.K multiplier coupling b
    abel
  rw [skewPart,he,sub_mul,sub_mul,trace_sub,trace_sub,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,trace_smul,trace_smul,trace_smul]
  simp only [DPhys,diagonal_mul_diagonal,diagonal_trace_zero,smul_eq_mul,mul_zero,sub_zero,
    zero_sub,neg_neg]
  rw [← mul_div_cancel_left₀ (∑ i, ∑ j, upper x y i j) (by norm_num : (2:ℝ) ≠ 0),
    ← cross_trace]
  unfold b
  have hb := bPhys_pos n
  by_cases hl : z.lam = 0
  · simp [hl]
  field_simp

variable {Z : ℕ → Param} {η : ℕ → ℝ} {x y : ∀ a, Fin (dim a) → ℝ}
  {u v : ℤ → ℝ} {k m : ℕ → ℕ}

theorem skew_central (hz : ParameterLimit (fun a => bPhys (2*a)) η Z)
    (hx : Localized x (fun a => 2*a) u) (hy : Localized y (fun a => 2*a) v) :
    Tendsto (fun a => skewPart (2*a) (Z a) (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)))
      atTop (𝓝 (5/8 * ∑' i, AppendixB.skewTerm u v i)) := by
  have hs := weighted_central hx hy (fun a => amplitude_bound (2*a) (2*a))
    (fun a => upper_hasSum (n:=2*a) (x a) (y a) (2*a)) amplitude_limit
  have h := (hz.h.mul hs).div_const 2
  rw [show 5/16 * (4 * ∑' i, AppendixB.skewTerm u v i) / 2 =
      5/8 * ∑' i, AppendixB.skewTerm u v i by ring] at h
  exact h.congr' (Eventually.of_forall fun a => (skewPart_eq (n:=2*a) (Z a) (x a) (y a)).symm)

theorem skew_apart (hz : ParameterLimit (fun a => bPhys (2*a)) η Z)
    (hx : Localized x k u) (hy : Localized y m v) (h : Apart k m) :
    Tendsto (fun a => skewPart (2*a) (Z a) (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)))
      atTop (𝓝 0) := by
  have hs := weighted_apart hx hy (fun a => amplitude_bound (2*a) (k a))
    (fun a => upper_hasSum (n:=2*a) (x a) (y a) (k a)) h
  have ht := (hz.h.mul hs).div_const 2
  rw [mul_zero,zero_div] at ht
  exact ht.congr' (Eventually.of_forall fun a => (skewPart_eq (n:=2*a) (Z a) (x a) (y a)).symm)

end SynchronousBinary.Tsirelson.Band.Distances
