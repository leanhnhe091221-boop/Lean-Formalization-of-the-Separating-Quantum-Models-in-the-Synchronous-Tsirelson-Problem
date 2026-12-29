import SynchronousBinary.Tsirelson.WordForcing

/-! The inner-corner coefficients are controlled by the exact projection
defects. This estimate permits a single choice of the second lengths for
each prescribed accuracy, even when the first parameters vary. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Level
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
variable {η : ℝ} {x : Pos m → ℝ} {M R : Moments (Pos m)}

def bad (h : ι) (x : Pos m → ℝ) (R : Moments (Pos m)) :=
  ∑ u, ((if u.1 = h then (u.2.val:ℝ) * x u else 0) + (x u - R u u))

lemma Valid.erase (v : Valid η x M R) (u : Pos m) :
    (∑ w ∈ univ.erase u, R u w) = x u - R u u := by
  rw [← v.rrow,sum_erase_eq_sub (mem_univ u)]

omit [DecidableEq ι] in
lemma Valid.defect (v : Valid η x M R) (u : Pos m) : 0 ≤ x u - R u u := by
  apply sub_nonneg.mpr
  rw [← v.rrow]
  exact single_le_sum (f := R u) (fun i _ => v.rnonneg u i) (mem_univ u)

lemma Valid.bad_entry (v : Valid η x M R) (h : ι) (u : Pos m) :
    0 ≤ (if u.1 = h then (u.2.val:ℝ)*x u else 0) + (x u - R u u) := by
  refine add_nonneg ?_ (v.defect u)
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (v.nonneg _)
  · exact le_rfl

lemma Valid.bad_nonneg (v : Valid η x M R) (h : ι) : 0 ≤ bad h x R :=
  sum_nonneg fun u _ => v.bad_entry h u

lemma Valid.bad_zero (v : Valid η x M R) (h : ι) (hz : bad h x R = 0) (u : Pos m) :
    M u u = x u ∧ (u.1 = h → 0 < u.2.val → x u = 0) := by
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => v.bad_entry h i)).mp hz u (mem_univ u)
  have h₁ := v.defect u
  have h₂ : 0 ≤ (u.2.val:ℝ)*x u := mul_nonneg (Nat.cast_nonneg _) (v.nonneg _)
  constructor
  · rw [v.diag]
    split at he <;> linarith only [h₁,h₂,he]
  · intro hh hu
    rw [if_pos hh] at he
    exact (mul_eq_zero.mp (by linarith : (u.2.val:ℝ)*x u = 0)).resolve_left (by positivity)

variable (E : Option ι → Option ι → ℝ)

omit [Fintype ι] [DecidableEq ι] in
lemma cstar_diag (hd : ∀ a, E a a = 0) (u : Pos m) : Cstar 0 E u u = 0 := by
  simp [Cstar,pairCost,hd]

lemma Valid.edge_bound (v : Valid η x M R) (hd : ∀ a, E a a = 0) (u : Pos m)
    (K : ℝ) (hk : ∀ w, -K ≤ Cstar 0 E u w) :
    -K * (x u - R u u) ≤ ∑ w, Cstar 0 E u w * R u w := by
  rw [← v.erase u,mul_sum,← sum_erase_add _ (fun w => Cstar 0 E u w * R u w) (mem_univ u),
    cstar_diag E hd,zero_mul,add_zero]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hk w) (v.rnonneg u w)


theorem Valid.coercive (v : Valid η x M R) (hd : ∀ a, E a a = 0)
    (q : ι → ℝ) (h : ι) (n K γ : ℝ) (hg : n ≤ 2*γ)
    (hk : ∀ u w : Pos m, -K ≤ Cstar 0 E u w)
    (hq : ∀ i, n + K ≤ -q i) :
    n * bad h x R ≤ penalty q (fun i => if i = h then γ else 0) E x R := by
  rw [bad,penalty,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hs := v.edge_bound E hd u K (hk u)
  have he := mul_le_mul_of_nonneg_right (hq u.1) (v.defect u)
  have hp := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (Nat.cast_nonneg u.2.val) (v.nonneg u))
  by_cases h' : u.1 = h
  · rw [if_pos h',if_pos h']
    linarith only [he,hs,hp]
  · rw [if_neg h',if_neg h']
    linarith only [he,hs]


theorem Valid.penalty_zero (v : Valid η x M R) (hd : ∀ a, E a a = 0)
    (q : ι → ℝ) (h : ι) (γ : ℝ) (hz : bad h x R = 0) :
    penalty q (fun i => if i = h then γ else 0) E x R = 0 := by
  rw [penalty,← sum_add_distrib]
  refine sum_eq_zero fun u _ => ?_
  have hu := v.bad_zero h hz u
  have hx : x u - R u u = 0 := by rw [← v.diag,hu.1,sub_self]
  have hR : ∀ w ∈ univ.erase u, R u w = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun w _ => v.rnonneg u w)).mp ((v.erase u).trans hx)
  have he : (∑ w, Cstar 0 E u w * R u w) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    by_cases he : w = u
    · subst w; rw [cstar_diag E hd,zero_mul]
    · rw [hR w (mem_erase.mpr ⟨he,hw⟩),mul_zero]
  rw [hx,he,mul_zero,add_zero,add_zero]
  split
  · rename_i hi
    by_cases hk : 0 < u.2.val
    · rw [hu.2 hi hk,mul_zero]
    · simp [Nat.eq_zero_of_le_zero (le_of_not_gt hk)]
  · simp

end SynchronousBinary.Tsirelson.Word.Force
