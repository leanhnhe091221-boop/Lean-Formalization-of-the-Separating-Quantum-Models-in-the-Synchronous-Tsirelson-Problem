import SynchronousBinary.Tsirelson.HornKernelWords

/-! Bounds on the diagonal terms of the word sums. The operator
norm can grow exponentially, while the trace grows only by the
defect in the second moment times this operator norm. -/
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

def T (n : ℕ) := ∑ w ∈ words I n, eval X w * star (eval X w)

omit [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem T_zero : T X 0 = 1 := by simp [T,words,eval]

theorem T_nonneg (n : ℕ) : 0 ≤ T X n :=
  Finset.sum_nonneg (fun _ _ => mul_star_self_nonneg _)

theorem T_succ (n : ℕ) : T X (n+1) ≤ ∑ i, X i * T X n * star (X i) := by
  rw [T,words_sum,T]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => ?_
  split
  · exact star_right_conjugate_nonneg (mul_star_self_nonneg _) _
  · simp only [eval_cons,star_mul,mul_assoc,le_refl]

theorem T_bound (hx : ∀ i, IsSelfAdjoint (X i)) (hg : mass X ≤ (3:ℝ) • (1:B))
    (n : ℕ) : T X n ≤ (3:ℝ)^n • (1:B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (T_succ X n).trans
    apply (Finset.sum_le_sum fun i _ => star_right_conjugate_le_conjugate ih (X i)).trans
    simp only [fun i => (hx i).star_eq,mul_smul_comm,mul_one,smul_mul_assoc,← Finset.smul_sum]
    rw [pow_succ,mul_smul]
    exact smul_le_smul_of_nonneg_left hg (by positivity)

theorem T_norm (hx : ∀ i, IsSelfAdjoint (X i)) (hg : mass X ≤ (3:ℝ) • (1:B))
    (n : ℕ) : ‖T X n‖ ≤ (3:ℝ)^n := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (T_nonneg X n)).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  exact T_bound X hx hg n

theorem T_trace_step (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hx : ∀ i, IsSelfAdjoint (X i))
    (n : ℕ) : realTr τ (T X (n+1)) ≤ realTr τ (mass X * T X n) := by
  apply (tr_mono τ (T_succ X n)).trans_eq
  rw [map_sum,mass,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hx i).star_eq,mul_assoc (X i) (X i)]
  exact congrArg Complex.re (cyc (X i * T X n) (X i))

theorem T_trace (h1 : τ 1 = 1) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : mass X ≤ (3:ℝ) • (1:B))
    {P : B} (hp : P ≤ 1) {ε : ℝ} (ha : ‖τ.toPreGNS (mass X - P)‖ ≤ ε) (n : ℕ) :
    realTr τ (T X n) ≤ 1 + ε * (3:ℝ)^n := by
  have he := (norm_nonneg _).trans ha
  induction n with
  | zero =>
    rw [T_zero,show realTr τ 1 = 1 from (congrArg Complex.re h1 : _)]
    simpa using he
  | succ n ih =>
    apply (T_trace_step X τ cyc hx n).trans
    have hb : realTr τ ((mass X-P) * T X n) ≤ ε * 3^n := by
      apply (Complex.re_le_norm (τ ((mass X-P) * T X n))).trans
      apply (Response.trace_pair_bound τ cyc _ _).trans
      exact mul_le_mul ha ((traceTwoNorm_le τ h1 _).trans (T_norm X hx hg n)) (norm_nonneg _) he
    have hc := tr_mul_mono τ cyc hp (T_nonneg X n)
    rw [one_mul] at hc
    rw [sub_mul,map_sub] at hb
    rw [pow_succ]
    linarith [mul_nonneg he (show 0 ≤ (3:ℝ)^n by positivity)]

end SynchronousBinary.Tsirelson.Weighted.Horn.Walk
