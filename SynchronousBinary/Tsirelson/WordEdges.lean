import SynchronousBinary.Tsirelson.WordVisits
import SynchronousBinary.Tsirelson.ScalarScore

/-! The inner-corner coefficients in (10.5). Reindex by the final edge of
a word. Different final labels force both words onto an exceptional level. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace

variable {ι : Type*} {m : ι → ℕ} {N : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype (low m N)]

def last (u : Pos m) (p : ℕ) : Option ι := if p = suffix u then some u.1 else none

omit [DecidableEq ι] in
lemma edge_sum (hN : ∀ i, 2*m i < N) (g : Option ι → W ι → ℝ)
    (hg : ∀ a w, 1 < ScalarTrace.cost (labelCost m N) w → g a w = 0)
    (hz : ∀ p, g none (none :: zeros p) = 0) :
    (∑ a, ∑ w : low m N, g a (a :: w.val)) =
      ∑ u : Pos m, ∑ p ∈ range (suffix u+1), g (last u p) (marked u p) := by
  have he (i : ι) :
      (∑ w : low m N, g (some i) (some i :: w.val)) =
        ∑ k ∈ range (m i + 1), g (some i) (some i :: zeros k) := by
    rw [lower_sum hN (fun w => g (some i) (some i :: w))]
    have hm : (∑ u : Pos m, ∑ p ∈ range (suffix u),
        g (some i) (some i :: marked u (p+1))) = 0 :=
      sum_eq_zero fun u _ => sum_eq_zero fun p hp =>
        hg _ _ (more_marked hN i u (p+1) (mem_range.mp hp))
    rw [hm,add_zero]
    refine (sum_subset (range_mono (by have := hN i; omega : m i + 1 ≤ N + 1)) ?_).symm
    intro k _ hk
    apply hg
    rw [past_iff hN,mass_cons,weight,zeros,mass_zero]
    have := hN i
    rw [mem_range] at hk
    omega
  rw [Fintype.sum_option,lower_sum hN (fun w => g none (none :: w))]
  simp only [hz,sum_const_zero,zero_add,he]
  have ha : (∑ i, ∑ k ∈ range (m i+1), g (some i) (some i :: zeros k)) =
      ∑ u : Pos m, g (some u.1) (marked u (suffix u)) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simp [marked,zeros]
  rw [ha,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_range_succ,last,if_pos rfl]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hh := mem_range.mp hp
  rw [last,if_neg hh.ne,marked_succ u p hh]


variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] {η : ℝ}
variable [Fintype (high m N)] (F : Frame (labelCost m N) 1 η A)
  (hN : ∀ i, 2*m i < N) (σ : A →ₗ[ℝ] ℝ) (E : Option ι → Option ι → ℝ)

def edge (a b : Option ι) (u v : W ι) := E a b * σ (F.G u v * F.G v u)

include hN
omit [Fintype ι] [DecidableEq ι] in
lemma zero_edge (hd : E none none = 0) (p : ℕ) (b : Option ι) (v : W ι) :
    edge F σ E none b (none :: zeros p) (b :: v) = 0 := by
  cases b with
  | none => simp [edge,hd]
  | some j =>
    by_cases h : 1 < ScalarTrace.cost (labelCost m N) (some j :: v)
    · simp [edge,F.G_past_right _ h]
    have hm := le_of_not_gt (mt (past_iff hN _).mpr h)
    have hv : mass m N v ≤ N := by
      rw [mass_cons,weight] at hm
      have := hN j
      omega
    have ne : mass m N (none :: zeros p) ≠ mass m N (some j :: v) := by
      rw [low_mass m hN _ hv,mass_cons,mass_cons,zeros,mass_zero,mass_zero,weight,weight]
      have := hN j
      omega
    simp [edge,diff_mass F hN ne]


omit [DecidableEq ι] in
theorem edge_reduce (hd : E none none = 0) :
    (∑ a, ∑ b, ∑ u : low m N, ∑ v : low m N, edge F σ E a b (a :: u.val) (b :: v.val)) =
      ∑ u : Pos m, ∑ v : Pos m, ∑ p ∈ range (suffix u+1), ∑ q ∈ range (suffix v+1),
        edge F σ E (last u p) (last v q) (marked u p) (marked v q) := by
  let g (a : Option ι) (u : W ι) :=
    ∑ b, ∑ v : low m N, edge F σ E a b u (b :: v.val)
  have hp (a : Option ι) (u : W ι) (hu : 1 < ScalarTrace.cost (labelCost m N) u) :
      g a u = 0 := by simp [g,edge,F.G_past_left hu]
  have hz (p : ℕ) : g none (none :: zeros p) = 0 := by
    simp only [g,zero_edge F hN σ E hd,sum_const_zero]
  calc
    _ = ∑ a, ∑ u : low m N, g a (a :: u.val) := sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      rw [edge_sum hN g hp hz]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm (s := univ) (t := range (suffix u+1))]
      refine sum_congr rfl fun p hp => ?_
      apply edge_sum hN (fun b v => edge F σ E (last u p) b (marked u p) v)
      · intro b v hv
        simp [edge,F.G_past_right _ hv]
      · intro q
        have hm := marked_mass u p (Nat.le_of_lt_succ (mem_range.mp hp)) hN
        have hn : mass m N (marked u p) ≠ mass m N (none :: zeros q) := by
          rw [mass_cons,weight,zeros,mass_zero]; omega
        simp [edge,diff_mass F hN hn]


lemma edge_same (hd : ∀ i, E i i = 0)
    (cyc : ∀ a b, σ (a*b) = σ (b*a)) (u v : Pos m) (p : ℕ)
    (hu : p ≤ suffix u) (hv : p ≤ suffix v) :
    edge F σ E (last u p) (last v p) (marked u p) (marked v p) =
      E (last u p) (last v p) *
        σ (Y (topColumn F hN) u * Y (topColumn F hN) v) := by
  by_cases h : u = v
  · subst v; simp [edge,hd]
  · rw [edge,marked_eq F hN u v p hu hv,marked_eq F hN v u p hv hu,
      if_neg h,if_neg (Ne.symm h),zero_add,zero_add,traceQ F hN σ cyc]

lemma edge_pair (hd : ∀ i, E i i = 0)
    (cyc : ∀ a b, σ (a*b) = σ (b*a)) (u v : Pos m) :
    (∑ p ∈ range (suffix u+1), ∑ q ∈ range (suffix v+1),
        edge F σ E (last u p) (last v q) (marked u p) (marked v q)) =
      Cstar 0 E u v * σ (Y (topColumn F hN) u * Y (topColumn F hN) v) := by
  let s := min (suffix u) (suffix v)
  have hs : s ≤ suffix u := min_le_left _ _
  have ht : s ≤ suffix v := min_le_right _ _
  rw [sum_eq_single s, sum_eq_single s,edge_same F hN σ E hd cyc u v s hs ht]
  · congr 1
    unfold s Cstar pairCost last
    rw [zero_mul,zero_add]
    split_ifs <;> first | rfl | omega
  · intro p hp hne
    simp [edge,marked_ne F hN u v hs (Nat.le_of_lt_succ (mem_range.mp hp)) (Ne.symm hne)]
  · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le ht))).elim
  · intro p hp hne
    refine sum_eq_zero fun q hq => ?_
    have hu := Nat.le_of_lt_succ (mem_range.mp hp)
    have hv := Nat.le_of_lt_succ (mem_range.mp hq)
    by_cases he : p = q
    · subst q
      have h₁ : p ≠ suffix u := by unfold s at hne; omega
      have h₂ : p ≠ suffix v := by unfold s at hne; omega
      simp [edge,last,h₁,h₂,hd]
    · simp [edge,marked_ne F hN u v hu hv he]
  · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hs))).elim


/-- The part of the inner-corner array contributed by E. -/
theorem inner_count (hd : ∀ i, E i i = 0) (cyc : ∀ a b, σ (a*b) = σ (b*a)) :
    (∑ a, ∑ b, E a b * ∑ u : low m N, ∑ v : low m N,
      σ (F.G (a :: u.val) (b :: v.val) * F.G (b :: v.val) (a :: u.val))) =
      ∑ u : Pos m, ∑ v : Pos m, Cstar 0 E u v *
        σ (Y (topColumn F hN) u * Y (topColumn F hN) v) := by
  have h := edge_reduce F hN σ E (hd none)
  simp_rw [edge_pair F hN σ E hd cyc] at h
  simpa only [edge,mul_sum] using h

end SynchronousBinary.Tsirelson.Word.Level
