import SynchronousBinary.Tsirelson.WordVisits

/-! Splitting the outer-corner quadratic score into the singleton prefix
levels and the compressions at equal remaining suffix length. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace
variable {ι A : Type*} {m : ι → ℕ} {N : ℕ} {η : ℝ}
variable [Fintype ι] [DecidableEq ι] [Fintype (low m N)] [Fintype (high m N)]
variable [Ring A] [StarRing A] [Algebra ℝ A]
variable (F : Frame (labelCost m N) 1 η A)
  (hN : ∀ i, 2*m i < N) (σ : A →ₗ[ℝ] ℝ)


def block (a : Option ι) (p : ℕ) := F.G (a :: zeros p) (a :: zeros p)

def outer (a b : Option ι) (u v : W ι) : ℝ :=
  σ (F.G (a :: u) (a :: v) * F.G (b :: v) (b :: u))

def tailBlock (u v : Pos m) (p : ℕ) :=
  (if u = v then (p:ℝ) • F.e else 0) + Q F hN u v

def tailTerm (u v : Pos m) (p : ℕ) :=
  σ (tailBlock F hN u v p * tailBlock F hN v u p)

theorem outer_linear (a : Option ι) :
    (∑ w : low m N, σ (F.G (a :: w.val) (a :: w.val))) =
      (∑ p ∈ range (N+1), σ (block F a p)) +
        if a = none then ∑ u : Pos m, ∑ p ∈ range (suffix u), σ (tailBlock F hN u u p)
          else 0 := by
  rw [lower_sum hN (fun w => σ (F.G (a :: w) (a :: w)))]
  congr 1
  cases a with
  | none =>
    rw [if_pos rfl]
    refine sum_congr rfl fun u _ => sum_congr rfl fun p hp => ?_
    rw [marked_succ u p (mem_range.mp hp),marked_eq F hN u u p
      (mem_range.mp hp).le (mem_range.mp hp).le]
    rfl
  | some i =>
    rw [if_neg (by simp)]
    refine sum_eq_zero fun u _ => sum_eq_zero fun p hp => ?_
    rw [F.G_past_left (more_marked hN i u _ (mem_range.mp hp)),map_zero]

include hN

omit [DecidableEq ι] in
lemma outer_zeros (a b : Option ι) (k : ℕ) (hk : k ≤ N) :
    (∑ w : low m N, outer F σ a b (zeros k) w.val) = σ (block F a k * block F b k) := by
  rw [lower_sum hN (outer F σ a b (zeros k))]
  have hz : (∑ u : Pos m, ∑ p ∈ range (suffix u),
      outer F σ a b (zeros k) (marked u (p+1))) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun p hp => ?_
    rw [outer,(cross F hN a k u _ (mem_range.mp hp)).1,zero_mul,map_zero]
  rw [hz,add_zero,sum_eq_single k]
  · rfl
  · intro l _ hl
    rw [outer,diff_mass F hN (by rw [mass_cons,mass_cons,zeros,zeros,mass_zero,mass_zero]; omega),
      zero_mul,map_zero]
  · simp [hk]

omit [DecidableEq ι] in
lemma outer_marked (a b : Option ι) (u : Pos m) (p : ℕ) (hp : p < suffix u) :
    (∑ w : low m N, outer F σ a b (marked u (p+1)) w.val) =
      ∑ v : Pos m, ∑ q ∈ range (suffix v),
        outer F σ a b (marked u (p+1)) (marked v (q+1)) := by
  rw [lower_sum hN (outer F σ a b (marked u (p+1)))]
  have hz : (∑ k ∈ range (N+1), outer F σ a b (marked u (p+1)) (zeros k)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [outer,(cross F hN a k u _ hp).2,zero_mul,map_zero]
  rw [hz,zero_add]


lemma tail_sum (a b : Option ι) (u v : Pos m) :
    (∑ p ∈ range (suffix u), ∑ q ∈ range (suffix v),
      outer F σ a b (marked u (p+1)) (marked v (q+1))) =
    if a = none ∧ b = none then
      ∑ p ∈ range (min (suffix u) (suffix v)), tailTerm F hN σ u v p else 0 := by
  by_cases ha : a = none
  case neg =>
    rw [if_neg (by simp [ha])]
    cases a with
    | none => contradiction
    | some i =>
      refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
      rw [outer,F.G_past_left (more_marked hN i u _ (mem_range.mp hp)),zero_mul,map_zero]
  by_cases hb : b = none
  case neg =>
    rw [if_neg (by simp [hb])]
    cases b with
    | none => contradiction
    | some i =>
      refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
      rw [outer,F.G_past_left (more_marked hN i v _ (mem_range.mp hq)),mul_zero,map_zero]
  subst a; subst b
  rw [if_pos ⟨rfl,rfl⟩]
  let f := fun p q => outer F σ none none (marked u (p+1)) (marked v (q+1))
  have hzero (p q : ℕ) (hp : p < suffix u) (hq : q < suffix v) (hne : p ≠ q) : f p q = 0 := by
    unfold f
    rw [outer,marked_succ u p hp,marked_succ v q hq,
      marked_ne F hN u v hp.le hq.le hne,zero_mul,map_zero]
  calc
    _ = ∑ p ∈ range (min (suffix u) (suffix v)), ∑ q ∈ range (suffix v), f p q := by
      apply Eq.symm
      refine sum_subset (range_mono (min_le_left _ _)) fun p hp hn => ?_
      rw [mem_range] at hp hn
      exact sum_eq_zero fun q hq => hzero p q hp (mem_range.mp hq)
        (by have := mem_range.mp hq; omega)
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hu,hv⟩ := lt_min_iff.mp (mem_range.mp hp)
      rw [sum_eq_single p]
      · unfold f
        rw [outer,marked_succ u p hu,marked_succ v p hv,marked_eq F hN u v p hu.le hv.le,
          marked_eq F hN v u p hv.le hu.le]
        rfl
      · exact fun q hq hne => hzero p q hu (mem_range.mp hq) (Ne.symm hne)
      · exact fun h => (h (mem_range.mpr hv)).elim


theorem outer_reduce (a b : Option ι) :
    (∑ u : low m N, ∑ v : low m N, outer F σ a b u.val v.val) =
      (∑ p ∈ range (N+1), σ (block F a p * block F b p)) +
      if a = none ∧ b = none then ∑ u : Pos m, ∑ v : Pos m,
        ∑ p ∈ range (min (suffix u) (suffix v)), tailTerm F hN σ u v p else 0 := by
  rw [lower_sum hN (fun w => ∑ v : low m N, outer F σ a b w v.val)]
  congr 1
  · exact sum_congr rfl fun p hp => outer_zeros F hN σ a b p (Nat.le_of_lt_succ (mem_range.mp hp))
  · rw [ite_sum_zero]
    refine sum_congr rfl fun u _ => ?_
    rw [ite_sum_zero]
    simp_rw [← tail_sum F hN σ a b]
    rw [sum_comm (s := univ) (t := range (suffix u))]
    exact sum_congr rfl fun p hp => outer_marked F hN σ a b u p (mem_range.mp hp)

/-- Constant from squaring the identity parts in a suffix compression. -/
def tailConst (m : ι → ℕ) : ℝ := ∑ u : Pos m, ∑ p ∈ range (suffix u), (p:ℝ)^2

omit [Fintype ι] in
lemma tail_value (he : σ F.e = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (u v : Pos m) (p : ℕ) :
    tailTerm F hN σ u v p =
      (if u = v then (p:ℝ)^2 + 2*p*σ (X (topColumn F hN) u) else 0) +
        σ (Y (topColumn F hN) u * Y (topColumn F hN) v) := by
  rw [tailTerm,← traceQ F hN σ cyc]
  by_cases h : u = v
  · subst v
    simp only [tailBlock,if_true,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      leftQ,rightQ,F.ep.isIdempotentElem.eq,map_add,map_smul,smul_eq_mul,he]
    simp only [diagQ]
    ring
  · simp [tailBlock,h,Ne.symm h]


theorem tail_count (he : σ F.e = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a)) :
    (∑ u : Pos m, ∑ v : Pos m, ∑ p ∈ range (min (suffix u) (suffix v)),
      tailTerm F hN σ u v p) =
      tailConst m + (∑ u : Pos m, 2 * tri (remSteps m u.1 u.2.val) *
        σ (X (topColumn F hN) u)) +
        ∑ u : Pos m, ∑ v : Pos m, (↑(min (suffix u) (suffix v)) : ℝ) *
          σ (Y (topColumn F hN) u * Y (topColumn F hN) v) := by
  simp only [tail_value F hN σ he cyc,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  congr 1
  rw [tailConst,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · simp only [min_self,if_true,sum_add_distrib,← sum_mul,← mul_sum]
    rw [show (∑ p ∈ range (suffix u), (p:ℝ)) = tri (remSteps m u.1 u.2.val) from
      lower_continuations m _ _]
  · intro v _ hne; simp [Ne.symm hne]
  · simp

end SynchronousBinary.Tsirelson.Word.Level
