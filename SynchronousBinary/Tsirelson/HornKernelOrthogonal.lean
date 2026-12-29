import SynchronousBinary.Tsirelson.HornKernelEnergy

/-! Orthogonality of words of different lengths and the even-word sum. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Walk
open scoped ComplexOrder CStarAlgebra
open TracialUltrapower SmoothTrace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {I : Type} [Fintype I] [DecidableEq I]
  {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (X : I → B) (τ : B →ₚ[ℂ] ℂ)

def Orthogonal (N : ℕ) :=
  ∀ v w : List I, v.length ≤ N → w.length ≤ N →
    v.IsChain (· ≠ ·) → w.IsChain (· ≠ ·) → v ≠ w →
    τ (star (eval X v) * eval X w) = 0

omit [StarOrderedRing B] in
theorem Q_trace (cyc : ∀ x y, τ (x*y) = τ (y*x)) {N : ℕ}
    (ho : Orthogonal X τ N) {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    realTr τ (star (Q X n) * Q X m) = if n = m then realTr τ (T X n) else 0 := by
  have hzero {v w : List I} (hv : v ∈ words I n) (hw : w ∈ words I m) (hne : v ≠ w) :
      realTr τ (star (eval X v) * eval X w) = 0 := by
    obtain ⟨hl,hc⟩ := words_mem hv
    obtain ⟨hl',hc'⟩ := words_mem hw
    exact congrArg Complex.re (ho v w (hl.le.trans hn) (hl'.le.trans hm) hc hc' hne)
  rw [Q,Q,star_sum,Finset.sum_mul,map_sum]
  split
  next h =>
    subst m
    rw [T,map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem v hv (fun w hw h => hzero hv hw h.symm)]
    exact congrArg Complex.re (cyc _ _)
  next h =>
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mul_sum,map_sum]
    refine Finset.sum_eq_zero fun w hw => hzero hv hw ?_
    rintro rfl
    exact h ((words_mem hv).1.symm.trans (words_mem hw).1)

/-- A sum over all positive even lengths up to `2*m`, with alternating signs. -/
def packet (m : ℕ) := ∑ i ∈ Finset.range m, ((-1:ℝ)^(i+1)) • Q X (2*(i+1))

omit [PartialOrder B] [StarOrderedRing B] in
theorem packet_kernel {c : ℝ} (hx : ∀ i, X i * X i * X i = c • X i)
    {K : B} (hkg : K * mass X = K) (hk : K * (∑ i, X i) = 0) (m : ℕ) :
    K * packet X m = (∑ i ∈ Finset.range m, (1-c)^i) • K := by
  rw [packet,Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,Q_kernel X hx hkg hk,smul_smul,← mul_assoc,←mul_pow]
  norm_num

theorem packet_norm (cyc : ∀ x y, τ (x*y) = τ (y*x)) {m : ℕ}
    (ho : Orthogonal X τ (2*m)) :
    ‖τ.toPreGNS (packet X m)‖^2 =
      ∑ i ∈ Finset.range m, realTr τ (T X (2*(i+1))) := by
  rw [gnssq,packet,star_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,map_sum]
  have get (j : ℕ) (hj : j ∈ Finset.range m) : 2*(j+1) ≤ 2*m := by
    rw [Finset.mem_range] at hj
    omega
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,←mul_pow,
      map_smul,smul_eq_mul,Q_trace X τ cyc ho (get i hi) (get i hi)]
    norm_num
  · intro j hj h
    rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
      Q_trace X τ cyc ho (get i hi) (get j hj),if_neg (by omega),smul_zero,smul_zero]

end SynchronousBinary.Tsirelson.Weighted.Horn.Walk
