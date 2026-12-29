import SynchronousBinary.Tsirelson.WordLevelGram

/-! Coefficient sums contributed by the pure prefix levels. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset

variable {ι : Type*} {m : ι → ℕ} {N : ℕ}

theorem truncate {n L : ℕ} (hn : n ≤ L) (f : ℕ → ℝ) :
    (∑ p ∈ range (L+1), if p ≤ n then f p else 0) = ∑ p ∈ range (n+1), f p := by
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter,mem_range]
  omega

def B (D : Option ι → Option ι → ℝ) (u v : Pos m) : ℝ :=
  pairCost (D none none) (D (some u.1) (some v.1)) (D (some u.1) none)
    (D none (some v.1)) u.2.val v.2.val

def Cstar (b : ℝ) (E : Option ι → Option ι → ℝ) (u v : Pos m) : ℝ :=
  pairCost b (E (some u.1) (some v.1)) (E (some u.1) none) (E none (some v.1))
    (suffix u) (suffix v)

variable [Fintype ι] [DecidableEq ι] (D : Option ι → Option ι → ℝ)

theorem visit_mul (p : ℕ) (u : Pos m) (f : Option ι → ℝ) :
    (∑ a, visit a p u * f a) = if p ≤ u.2.val then f (next u p) else 0 := by
  simpa only [smul_eq_mul] using visit_sum p u f

lemma visit_pair (p : ℕ) (u v : Pos m) :
    (∑ a, ∑ b, D a b * (visit a p u * visit b p v)) =
      if p ≤ min u.2.val v.2.val then D (next u p) (next v p) else 0 := by
  have h (a : Option ι) : (∑ b, D a b * (visit a p u * visit b p v)) =
      visit a p u * (if p ≤ v.2.val then D a (next v p) else 0) := by
    rw [← visit_mul p v (D a),mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h]
  rw [visit_mul p u (fun a => if p ≤ v.2.val then D a (next v p) else 0)]
  split_ifs <;> first | rfl | omega

theorem prefix_pairs (hN : ∀ i, 2*m i < N) (u v : Pos m) :
    (∑ p ∈ range (N+1), ∑ a, ∑ b, D a b * (visit a p u * visit b p v)) = B D u v := by
  have hu := bound u
  have hn := hN u.1
  have h : min u.2.val v.2.val ≤ N := by omega
  simp_rw [visit_pair]
  rw [truncate h,B,← pair_cost_sum]
  refine sum_congr rfl fun p hp => ?_
  have ht := mem_range.mp hp
  unfold next
  split_ifs <;> first | rfl | omega


def prefixPhi (N : ℕ) (u : Pos m) : ℝ :=
  (∑ p ∈ range u.2.val, (D none none * nZero m N p +
    ∑ j, D none (some j) * remSteps m j p)) +
    D (some u.1) none * nZero m N u.2.val +
      ∑ j, D (some u.1) (some j) * remSteps m j u.2.val

theorem prefix_linear (hN : ∀ i, 2*m i < N) (u : Pos m) :
    (∑ p ∈ range (N+1), ∑ a, ∑ b, D a b * (visit a p u * base m N b p)) =
      prefixPhi D N u := by
  let g := fun (p : ℕ) (a : Option ι) => ∑ b, D a b * base m N b p
  have hg (p : ℕ) (a : Option ι) : g p a =
      D a none * nZero m N p + ∑ j, D a (some j) * remSteps m j p := by
    unfold g; rw [Fintype.sum_option]; rfl
  have h (p : ℕ) : (∑ a, ∑ b, D a b * (visit a p u * base m N b p)) =
      if p ≤ u.2.val then g p (next u p) else 0 := by
    rw [← visit_mul]
    refine sum_congr rfl fun a _ => ?_
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring
  have hu : u.2.val ≤ N := by have := bound u; have := hN u.1; omega
  simp_rw [h]
  rw [truncate hu,sum_range_succ]
  have ht : (∑ p ∈ range u.2.val, g p (next u p)) = ∑ p ∈ range u.2.val, g p none := by
    refine sum_congr rfl fun p hp => ?_
    rw [next,if_neg (mem_range.mp hp).ne]
  rw [ht,next,if_pos rfl]
  simp only [hg,prefixPhi,add_assoc]

theorem prefix_price (hN : ∀ i, 2*m i < N) (u : Pos m) (f : Option ι → ℝ) :
    (∑ p ∈ range (N+1), ∑ a, f a * visit a p u) =
      u.2.val * f none + f (some u.1) := by
  have h (p : ℕ) : (∑ a, f a * visit a p u) =
      if p ≤ u.2.val then f (next u p) else 0 := by
    simp_rw [mul_comm (f _)]
    exact visit_mul p u f
  have hu : u.2.val ≤ N := by have := bound u; have := hN u.1; omega
  simp_rw [h]
  rw [truncate hu,sum_range_succ]
  have ht : (∑ p ∈ range u.2.val, f (next u p)) = ∑ _ ∈ range u.2.val, f none := by
    refine sum_congr rfl fun p hp => ?_
    rw [next,if_neg (mem_range.mp hp).ne]
  rw [ht,next,if_pos rfl,sum_const,card_range,nsmul_eq_mul]

omit [DecidableEq ι] in
theorem phi_eq (hs : ∀ i j, D i j = D j i) (N : ℕ) (u : Pos m) :
    prefixPhi D N u + D none none * tri (remSteps m u.1 u.2.val) =
      phi m N (D none none) (fun j => D none (some j))
        (fun i j => D (some i) (some j)) u.1 u.2.val := by
  rw [prefixPhi,phi,hs (some u.1) none]

end SynchronousBinary.Tsirelson.Word.Level
