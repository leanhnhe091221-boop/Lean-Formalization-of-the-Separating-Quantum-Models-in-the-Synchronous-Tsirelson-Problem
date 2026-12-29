import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! §§14–15. Two-window localization and the cumulative-square terms of (15.4).
Use indices 0,...,2n for dimension d=2n+1. -/

noncomputable section
set_option maxHeartbeats 800000
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

def profile (Λ x : ℝ) := x - x^2 / Λ

theorem profile_roots {Λ : ℝ} (hΛ : 0 < Λ) (x a : ℝ) :
    profile Λ x - profile Λ a = (x-a)*(Λ-a-x)/Λ := by
  unfold profile
  field_simp
  ring

theorem profile_translate {Λ : ℝ} (hΛ : 0 < Λ) (r u : ℝ) :
    profile Λ (r+u) - profile Λ r = (1-2*r/Λ)*u-u^2/Λ := by
  rw [profile_roots hΛ]
  field_simp
  ring

/-- Distance to the nearer root, without asymptotic constants. -/
theorem profile_distance {Λ : ℝ} (hΛ : 0 < Λ) (x a : ℝ) :
    |Λ - 2*a| * min |x-a| |Λ-a-x| / (2*Λ) ≤ |profile Λ x - profile Λ a| := by
  have h : |Λ-2*a| ≤ |x-a| + |Λ-a-x| := by
    rw [show Λ-2*a = (x-a)+(Λ-a-x) by ring]
    exact abs_add_le _ _
  have h₁ := mul_le_mul_of_nonneg_right h
    (le_min (abs_nonneg (x-a)) (abs_nonneg (Λ-a-x)))
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right |x-a| |Λ-a-x|) (abs_nonneg (x-a))
  have h₃ := mul_le_mul_of_nonneg_left (min_le_left |x-a| |Λ-a-x|) (abs_nonneg (Λ-a-x))
  rw [profile_roots hΛ,abs_div,abs_mul,abs_of_pos hΛ]
  field_simp
  linarith

/-- The off-window L² mass bound used in Lemma 14.1. The right side is
the norm bound on the residual of the diagonal equation. -/
theorem two_windows {ι : Type*} [Fintype ι] (ξ v : ι → ℝ) (s : Finset ι)
    {Λ : ℝ} (hΛ : 0 < Λ) (a c M R : ℝ) (hc : 0 < c) (hm : 0 < M)
    (hsep : 2*Λ*c ≤ |Λ - 2*a|)
    (hout : ∀ i ∈ s, M ≤ min |ξ i - a| |Λ-a-ξ i|)
    (hres : ∑ i, ((profile Λ (ξ i) - profile Λ a) * v i)^2 ≤ R^2) :
    ∑ i ∈ s, (v i)^2 ≤ (R/(c*M))^2 := by
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (c*M)^2),Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg ((profile Λ (ξ i) - profile Λ a) * v i))) hres)
  intro i hi
  have h₁ : c*M ≤ |profile Λ (ξ i) - profile Λ a| := by
    refine le_trans ?_ (profile_distance hΛ (ξ i) a)
    rw [le_div_iff₀ (by positivity : 0 < 2*Λ)]
    convert mul_le_mul hsep (hout i hi) hm.le (abs_nonneg _) using 1
    ring
  have h₂ := sq_le_sq' (show -|profile Λ (ξ i) - profile Λ a| ≤ c*M by
    exact (neg_nonpos.mpr (abs_nonneg _)).trans (by positivity)) h₁
  rw [sq_abs] at h₂
  rw [mul_pow (profile Λ (ξ i) - profile Λ a),mul_comm ((v i)^2)]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

def oddMass (k : ℕ) : ℝ := if k % 2 = 1 then 1 else 0

/-- Pair an even site with the following odd one. -/
def kernel (n k : ℕ) (Λ : ℝ) :=
  ∑ j ∈ Finset.range n,
    ((if k ≤ 2*j+1 then (1:ℝ) else 0) +
      (if k ≤ 2*j then 2/Λ - 1 else 0))

theorem kernel_closed (n k : ℕ) (Λ : ℝ) (hk : k ≤ 2*n) :
    kernel n k Λ = oddMass k + (2*(n:ℝ) - k - oddMass k)/Λ := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    simp [this,kernel,oddMass]
  | succ n ih =>
    rw [kernel, Finset.sum_range_succ]
    by_cases h : k ≤ 2*n
    · rw [if_pos (by omega : k ≤ 2*n+1),if_pos h,← kernel,ih h]
      push_cast
      ring
    · have hz : kernel n k Λ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [if_neg (by omega : ¬ k ≤ 2*j+1),if_neg (by omega : ¬ k ≤ 2*j), add_zero]
      rw [← kernel,hz,if_neg h]
      rcases show k = 2*n+1 ∨ k = 2*n+2 by omega with e | e <;>
        subst k <;> simp only [oddMass] <;> split_ifs <;>
          first | omega | (push_cast; simp only [zero_add,add_zero]; ring_nf)

variable {ι : Type*} [Fintype ι]

def cum (ι : Type*) [Fintype ι] (slot : ι → ℕ) (w : ι → ℝ) (k : ℕ) :=
  ∑ i, if slot i ≤ k then w i else 0

def squares (n : ℕ) (Λ : ℝ) (slot : ι → ℕ) (w : ι → ℝ) :=
  ∑ j ∈ Finset.range n, ((cum ι slot w (2*j+1))^2 + (2/Λ - 1)*(cum ι slot w (2*j))^2)

theorem squares_kernel (n : ℕ) (Λ : ℝ) (slot : ι → ℕ) (w : ι → ℝ) :
    squares n Λ slot w = ∑ i, ∑ l, w i * w l * kernel n (max (slot i) (slot l)) Λ := by
  unfold squares kernel cum
  simp only [sq,Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  simp only [max_le_iff]
  split_ifs <;> first | tauto | ring

theorem kernel_error {n k : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (hk : k ≤ 2*n) :
    |kernel n k Λ - (oddMass k + (2*(n:ℝ)+1-k)/Λ)| ≤ 2/Λ := by
  have he : kernel n k Λ - (oddMass k + (2*(n:ℝ)+1-k)/Λ) = -(oddMass k + 1)/Λ := by
    rw [kernel_closed n k Λ hk]
    ring
  rw [he,abs_div,abs_of_pos hΛ,abs_neg]
  apply div_le_div_of_nonneg_right _ hΛ.le
  unfold oddMass
  split_ifs <;> norm_num

theorem cut_and_end (L γ : ℝ) (h : 20 < L) (hg : 0 < γ) (hg' : γ < 1) :
    let cut := 3/4 - (1-γ)/L
    3/5 < cut ∧ cut < 3/4 ∧ L*(1-cut) - (L/4 + 1) = -γ ∧
      1 + L*(1-3/4) - (L/4 + 1) = 0 ∧ L*(1-1/2) - (L/4 + 1) = L/4 - 1 := by
  have hl : 0 < L := by linarith
  dsimp
  refine ⟨?_,?_,?_,by ring,by ring⟩
  · rw [lt_sub_comm,div_lt_iff₀ hl]
    linarith
  · exact sub_lt_self _ (div_pos (by linarith) hl)
  · field_simp
    ring

end SynchronousBinary.Tsirelson.Band
