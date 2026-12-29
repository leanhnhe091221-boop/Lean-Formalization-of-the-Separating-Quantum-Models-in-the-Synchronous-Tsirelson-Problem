import SynchronousBinary.Tsirelson.AppendixB2Form
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The first term of (15.2). Grouping the nonnegative double series by its
maximum index identifies the paired sum and proves its absolute convergence. -/
noncomputable section
set_option maxHeartbeats 600000
namespace SynchronousBinary.Tsirelson.AppendixB

def prefixSq (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, if j ≤ i then u j ^ 2 else 0

def paired (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i % 2 = 0 then prefixSq u (i+1) * prefixSq v (i+1) - prefixSq u i * prefixSq v i
  else 0

variable {u v : ℤ → ℝ}

private theorem cut_summable (hu : Summable (fun i => u i ^ 2)) (n : ℤ) :
    Summable (fun j : ℤ => if j ≤ n then u j ^ 2 else 0) := by
  refine hu.of_nonneg_of_le (fun j => ?_) (fun j => ?_) <;> split <;> first | exact le_rfl | positivity

theorem prefix_step (hu : Summable (fun i => u i ^ 2)) (n : ℤ) :
    prefixSq u n = prefixSq u (n-1) + u n ^ 2 := by
  have h := (cut_summable hu (n-1)).hasSum.add (hasSum_ite_eq n (u n^2))
  change _ = (∑' j : ℤ, if j ≤ n-1 then u j^2 else 0) + u n^2
  rw [← h.tsum_eq]
  apply tsum_congr
  intro j
  by_cases he : j = n
  · subst j
    simp
  · simp only [if_neg he, add_zero, show (j ≤ n) ↔ (j ≤ n-1) by omega]

private def corner (u v : ℤ → ℝ) (n : ℤ) (z : ℤ × ℤ) : ℝ :=
  (if z.1 ≤ n then u z.1^2 else 0) * (if z.2 ≤ n then v z.2^2 else 0)

private theorem corner_sum (hu : Summable (fun i => u i ^ 2))
    (hv : Summable (fun i => v i ^ 2)) (n : ℤ) :
    HasSum (corner u v n) (prefixSq u n * prefixSq v n) := by
  have h := cut_summable hu n
  have k := cut_summable hv n
  have hk := h.mul_of_nonneg k (by intro j; simp only [Pi.zero_apply]; split <;> positivity) (by intro j; simp only [Pi.zero_apply]; split <;> positivity)
  unfold prefixSq
  rw [h.tsum_mul_tsum k hk]
  exact hk.hasSum

private def grouped (u v : ℤ → ℝ) (z : ℤ × ℤ) (n : ℤ) : ℝ :=
  if n = max z.1 z.2 - 1 then pathTerm u v z.1 z.2 else 0

private theorem grouped_pair (hu : Summable (fun i => u i ^ 2))
    (hv : Summable (fun i => v i ^ 2)) (n : ℤ) :
    HasSum (fun z => grouped u v z n) (paired u v n) := by
  unfold paired
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have he : (fun z => grouped u v z n) = fun z => corner u v (n+1) z - corner u v n z := by
      funext z
      unfold grouped pathTerm corner
      split_ifs <;> first | omega | simp
    rw [he]
    exact (corner_sum hu hv (n+1)).sub (corner_sum hu hv n)
  · rw [if_neg hn]
    have he : (fun z => grouped u v z n) = fun _ => 0 := by
      funext z
      unfold grouped pathTerm
      split_ifs <;> first | rfl | omega
    rw [he]
    exact hasSum_zero

theorem path_grouping (hu : Summable (fun i => u i ^ 2))
    (hv : Summable (fun i => v i ^ 2)) :
    HasSum (paired u v) (∑' z : ℤ × ℤ, pathTerm u v z.1 z.2) := by
  have hp : Summable (fun z : ℤ × ℤ => pathTerm u v z.1 z.2) := by
    apply (hu.mul_of_nonneg hv (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).of_nonneg_of_le
    · intro z; unfold pathTerm; split <;> positivity
    · intro z; unfold pathTerm; split <;> first | exact le_rfl | positivity
  have h : Summable (Function.uncurry (grouped u v)) := by
    have hnonneg : 0 ≤ Function.uncurry (grouped u v) := by
      intro z
      simp only [Pi.zero_apply, Function.uncurry, grouped, pathTerm]
      split_ifs <;> positivity
    apply (summable_prod_of_nonneg hnonneg).mpr
    constructor
    · exact fun z => (hasSum_ite_eq (max z.1 z.2 - 1) (pathTerm u v z.1 z.2)).summable
    · simpa only [Function.uncurry, grouped, tsum_ite_eq] using hp
  have hs := (h.comp_injective (i := Prod.swap) Prod.swap_injective).prod
  have he : (fun n => ∑' z, grouped u v z n) = paired u v :=
    funext fun n => (grouped_pair hu hv n).tsum_eq
  have hk : Summable (paired u v) := by
    rw [← he]
    exact hs
  have ht := h.tsum_comm
  rw [he] at ht
  simp only [grouped, tsum_ite_eq] at ht
  exact ht ▸ hk.hasSum

end SynchronousBinary.Tsirelson.AppendixB
