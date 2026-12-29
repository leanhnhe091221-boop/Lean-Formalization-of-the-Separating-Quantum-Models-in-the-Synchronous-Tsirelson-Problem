import SynchronousBinary.Tsirelson.WordOuter

/-! Linear and quadratic coefficients after summing the singleton prefix
blocks. Only the unit of the root corner is normalized. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace
variable {ι A : Type*} {m : ι → ℕ} {N : ℕ} {η : ℝ}
variable [Fintype ι] [DecidableEq ι] [Fintype (low m N)] [Fintype (high m N)]
variable [Ring A] [StarRing A] [Algebra ℝ A]
variable (F : Frame (labelCost m N) 1 η A)
  (hN : ∀ i, 2*m i < N) (σ : A →ₗ[ℝ] ℝ)


def Qsum (a : Option ι) (p : ℕ) : A := ∑ u : Pos m, visit a p u • Q F hN u u

lemma Qsum_left (a : Option ι) (p : ℕ) : F.e * Qsum F hN a p = Qsum F hN a p := by
  simp only [Qsum,mul_sum,mul_smul_comm,leftQ]

lemma Qsum_right (a : Option ι) (p : ℕ) : Qsum F hN a p * F.e = Qsum F hN a p := by
  simp only [Qsum,sum_mul,smul_mul_assoc,rightQ]

lemma Qsum_lin (a : Option ι) (p : ℕ) :
    σ (Qsum F hN a p) = ∑ u : Pos m, visit a p u * σ (X (topColumn F hN) u) := by
  simp only [Qsum,map_sum,map_smul,smul_eq_mul,diagQ]

lemma Qsum_pair (a b : Option ι) (p : ℕ) :
    σ (Qsum F hN a p * Qsum F hN b p) =
      ∑ u : Pos m, ∑ v : Pos m, (visit a p u * visit b p v) *
        σ (X (topColumn F hN) u * X (topColumn F hN) v) := by
  unfold Qsum
  rw [sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    smul_eq_mul,diagQ,mul_assoc]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_left_comm _ _ _


lemma block_pair (he : σ F.e = 1) (a b : Option ι) (p : ℕ) (hp : p ≤ N) :
    σ (block F a p * block F b p) = base m N a p * base m N b p +
      base m N b p * σ (Qsum F hN a p) + base m N a p * σ (Qsum F hN b p) +
      σ (Qsum F hN a p * Qsum F hN b p) := by
  have hb (a : Option ι) : block F a p = base m N a p • F.e + Qsum F hN a p :=
    prefix_eq F hN a p hp
  simp only [hb,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Qsum_left,
    Qsum_right,F.ep.isIdempotentElem.eq,map_add,map_smul,smul_eq_mul,he]
  ring

variable (D : Option ι → Option ι → ℝ)

lemma mixed_block (hs : ∀ a b, D a b = D b a) (p : ℕ) :
    (∑ a, ∑ b, D a b * (base m N a p * σ (Qsum F hN b p))) =
      ∑ a, ∑ b, D a b * (base m N b p * σ (Qsum F hN a p)) := by
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hs a b]


def agg (N : ℕ) (f : ℕ → Option ι → Option ι → ℝ) : ℝ :=
  ∑ p ∈ range (N+1), ∑ a, ∑ b, D a b * f p a b

omit [DecidableEq ι] in
lemma agg_sum (N : ℕ) {J : Type*} [Fintype J] (f : J → ℕ → Option ι → Option ι → ℝ) :
    agg D N (fun p a b => ∑ j, f j p a b) = ∑ j, agg D N (f j) := by
  unfold agg
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := range (N+1))]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (f := fun j a => ∑ b, D a b * f j p a b)]
  exact sum_congr rfl fun a _ => sum_comm

omit [DecidableEq ι] in
lemma agg_const (N : ℕ) (f : ℕ → Option ι → Option ι → ℝ) (x : ℝ) :
    agg D N (fun p a b => f p a b * x) = agg D N f * x := by
  simp only [agg,sum_mul,mul_assoc]


lemma mixed_sum :
    agg D N (fun p a b => base m N b p * σ (Qsum F hN a p)) =
      ∑ u : Pos m, prefixPhi D N u * σ (X (topColumn F hN) u) := by
  have he (p : ℕ) (a b : Option ι) :
      base m N b p * σ (Qsum F hN a p) =
        ∑ u : Pos m, (visit a p u * base m N b p) * σ (X (topColumn F hN) u) := by
    rw [Qsum_lin,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  simp_rw [he]
  rw [agg_sum D N (fun u p a b => (visit a p u * base m N b p) * σ (X (topColumn F hN) u))]
  refine sum_congr rfl fun u _ => ?_
  rw [agg_const D N (fun p a b => visit a p u * base m N b p),agg,prefix_linear D hN]

lemma quad_sum :
    agg D N (fun p a b => σ (Qsum F hN a p * Qsum F hN b p)) =
      ∑ u : Pos m, ∑ v : Pos m, B D u v *
        σ (X (topColumn F hN) u * X (topColumn F hN) v) := by
  simp_rw [Qsum_pair]
  let f := fun (u v : Pos m) p a b => (visit a p u * visit b p v) *
        σ (X (topColumn F hN) u * X (topColumn F hN) v)
  rw [agg_sum D N (fun u p a b => ∑ v, f u v p a b)]
  refine sum_congr rfl fun u _ => ?_
  rw [agg_sum D N (f u)]
  refine sum_congr rfl fun v _ => ?_
  unfold f
  rw [agg_const D N (fun p a b => visit a p u * visit b p v),agg,prefix_pairs D hN]


def prefixConst (m : ι → ℕ) (N : ℕ) :=
  agg D N (fun p a b => base m N a p * base m N b p)

theorem prefix_count (he : σ F.e = 1) (hs : ∀ a b, D a b = D b a) :
    (∑ a, ∑ b, D a b * (∑ p ∈ range (N+1), σ (block F a p * block F b p))) =
      prefixConst D m N + 2 * (∑ u : Pos m, prefixPhi D N u * σ (X (topColumn F hN) u)) +
        ∑ u : Pos m, ∑ v : Pos m, B D u v *
          σ (X (topColumn F hN) u * X (topColumn F hN) v) := by
  rw [← mixed_sum F hN σ D,← quad_sum F hN σ D]
  unfold prefixConst agg
  simp only [mul_sum]
  rw [sum_comm (f := fun p a => ∑ b, D a b * (base m N a p * base m N b p))]
  rw [sum_comm (f := fun a b => ∑ p ∈ range (N+1), D a b * σ (block F a p * block F b p))]
  rw [sum_comm (f := fun a p => ∑ b, D a b * (base m N a p * base m N b p))]
  have move : (∑ b, ∑ a, ∑ p ∈ range (N+1), D a b * σ (block F a p * block F b p)) =
      (∑ p ∈ range (N+1), ∑ a, ∑ b, D a b * σ (block F a p * block F b p)) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  rw [move,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' := Nat.le_of_lt_succ (mem_range.mp hp)
  simp only [block_pair F hN σ he _ _ p hp',mul_add,sum_add_distrib,
    mixed_block F hN σ D hs]
  simp only [← mul_sum]
  ring


def priceConst (m : ι → ℕ) (N : ℕ) (f : Option ι → ℝ) :=
  ∑ a, f a * (∑ p ∈ range (N+1), base m N a p)

/-- The exceptional letter contributes one copy of its price, at each
legal position, regardless of how long the suffix is. -/
theorem price_count (he : σ F.e = 1) (f : Option ι → ℝ) (hf : f none = 0) :
    (∑ a, f a * ∑ w : low m N, σ (F.G (a :: w.val) (a :: w.val))) =
      priceConst m N f + ∑ u : Pos m, f (some u.1) * σ (X (topColumn F hN) u) := by
  have hh (a : Option ι) : f a * (∑ w : low m N, σ (F.G (a :: w.val) (a :: w.val))) =
      f a * (∑ p ∈ range (N+1), base m N a p) +
        ∑ u : Pos m, (∑ p ∈ range (N+1), f a * visit a p u) * σ (X (topColumn F hN) u) := by
    rw [outer_linear F hN σ a,mul_add]
    have hz : f a * (if a = none then ∑ u : Pos m, ∑ p ∈ range (suffix u),
        σ (tailBlock F hN u u p) else 0) = 0 := by
      split
      · subst a; rw [hf,zero_mul]
      · rw [mul_zero]
    rw [hz,add_zero]
    simp only [mul_sum,sum_mul]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [block,prefix_eq F hN _ _ (Nat.le_of_lt_succ (mem_range.mp hp))]
    simp only [map_add,map_sum,map_smul,smul_eq_mul,he,mul_one,diagQ,mul_add,mul_sum,mul_assoc]
  simp_rw [hh]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul,sum_comm,prefix_price hN u f,hf,mul_zero,zero_add]

end SynchronousBinary.Tsirelson.Word.Level
