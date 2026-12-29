import SynchronousBinary.Tsirelson.UnbalancedFaceReflection

/-! Section 3.6. Iterating the scalar-sum recursion in both directions gives
sharp bounds on the diagonal entries of every point of (3.10). -/
noncomputable section
namespace SynchronousBinary.Tsirelson
namespace ScalarQuad

/-- Marginal at step d expressed in terms of its value at step one. -/
def atStep (d : ℕ) (x : ℝ) : ℝ :=
  if Even d then 1/2 + (1-x)/d else 1/2 + (x-1/2)/d

theorem atStep_one (x : ℝ) : atStep 1 x = x := by
  norm_num [atStep]

theorem atStep_succ {d : ℕ} (hd : 0 < d) (x : ℝ) :
    atStep (d+1) x = 1 - atStep d x / (2 + 1 / (d : ℝ) - 1) := by
  have h1 : 2 + 1 / (d : ℝ) - 1 ≠ 0 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have h2 : (d : ℝ) ≠ 0 := by positivity
  have h3 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 + 1 / (d : ℝ) - 1 = ((d : ℝ)+1)/d by field_simp; ring, div_div_eq_mul_div]
  simp only [atStep, Nat.even_add_one, Nat.cast_add, Nat.cast_one]
  by_cases h : Even d <;> simp only [h,not_true_eq_false,not_false_eq_true,if_true,if_false]
    <;> field_simp <;> ring

def start (j : Fin 4) : ScalarQuad 3 (fun i => if i = j then 0 else 1) where
  A := ℂ
  τ := LinearMap.id
  unit := rfl
  cyclic := mul_comm
  adj := fun _ => rfl
  positive x := by
    change 0 ≤ (star x * x).re
    simp [Complex.mul_re]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  P i := if i = j then 0 else 1
  proj i := by split <;> simp
  total := by
    have hz (i : Fin 4) : (if i = j then (0 : ℂ) else 1) = 1 - (if i = j then 1 else 0) := by
      split <;> simp
    simp_rw [hz]
    norm_num [Finset.sum_sub_distrib]
  diag i := by split <;> simp

theorem forward {d : ℕ} (hd : 0 < d) {t : Fin 4 → ℝ}
    (r : ScalarQuad (2 + 1 / (d : ℝ)) t) :
    Nonempty (ScalarQuad (2 + 1 / ((d+1 : ℕ) : ℝ))
      (fun i => 1 - t i / (2 + 1 / (d : ℝ) - 1))) := by
  have ha : 1 < 2 + 1 / (d : ℝ) := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have he : 4 - (2 + 1 / (d : ℝ))/(2 + 1 / (d : ℝ) - 1) = 2 + 1 / ((d+1 : ℕ) : ℝ) := by
    rw [show 2 + 1 / (d : ℝ) - 1 = ((d : ℝ)+1)/d by field_simp; ring, div_div_eq_mul_div]
    push_cast
    field_simp
    ring
  rw [← he]
  exact ⟨(r.reflect ha).complement⟩

theorem start_iterate {d : ℕ} (hd : 0 < d) (j : Fin 4) :
    Nonempty (ScalarQuad (2 + 1 / (d : ℝ))
      (fun i => atStep d (if i = j then 0 else 1))) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, div_one, atStep_one]
    norm_num
    exact ⟨start j⟩
  | succ d hd ih =>
    obtain ⟨r⟩ := ih
    simp only [atStep_succ hd]
    exact forward hd r

theorem reverse {d : ℕ} (hd : 0 < d) {t : Fin 4 → ℝ}
    (r : ScalarQuad (2 + 1 / ((d+1 : ℕ) : ℝ)) t) :
    Nonempty (ScalarQuad (2 + 1 / (d : ℝ))
      (fun i => (1-t i) * (2 + 1 / (d : ℝ) - 1))) := by
  have h1 : 1 < (d : ℝ)+1 := by exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hd)
  have ha : 1 < 4 - (2 + 1 / ((d+1 : ℕ) : ℝ)) := by
    have hz : 1 / ((d+1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_iff₀ (by positivity : 0 < ((d+1 : ℕ) : ℝ)), one_mul]
      simpa using h1
    linarith
  let a := 4 - (2 + 1 / ((d+1 : ℕ) : ℝ))
  have hne : a-1 ≠ 0 := (sub_pos.mpr ha).ne'
  have he : a / (a - 1) = 2 + 1 / (d : ℝ) := by
    apply (div_eq_iff hne).mpr
    unfold a
    push_cast
    field_simp
    ring
  have ht : (fun i => (1 - t i) / (a - 1)) =
      (fun i => (1 - t i) * (2 + 1 / (d : ℝ) - 1)) := by
    funext i
    rw [← he, div_sub_one hne, sub_sub_cancel, mul_one_div]
  rw [← ht, ← he]
  exact ⟨r.complement.reflect ha⟩

theorem atStep_range {d : ℕ} (hd : 0 < d) {t : Fin 4 → ℝ}
    (r : ScalarQuad (2 + 1 / (d : ℝ)) t) (i : Fin 4) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, t i = atStep d x := by
  induction d, hd using Nat.le_induction generalizing t with
  | base =>
    exact ⟨t i,⟨r.diag_nonneg i,r.diag_le i⟩,(atStep_one _).symm⟩
  | succ d hd ih =>
    obtain ⟨s⟩ := reverse hd r
    obtain ⟨x,hx,he⟩ := ih s
    refine ⟨x,hx,?_⟩
    have h1 : 2 + 1 / (d : ℝ) - 1 ≠ 0 := by
      have : 0 < 1 / (d : ℝ) := by positivity
      linarith
    rw [atStep_succ hd, ← he, mul_div_cancel_right₀ _ h1, sub_sub_cancel]

end ScalarQuad

/-- The face (3.10) is nonempty for every positive integer d. -/
theorem four_scalar_sum_moments {d : ℕ} (hd : 0 < d) :
    ∃ m ∈ D 4, (∑ i, m i i) = 2 + 1 / (d : ℝ) ∧
      (∑ i, ∑ j, m i j) = (2 + 1 / (d : ℝ))^2 := by
  obtain ⟨r⟩ := ScalarQuad.start_iterate hd 0
  obtain ⟨m,hm,hi,hs⟩ := r.moments
  exact ⟨m,hm,by simp_rw [hi]; exact r.sum_diag,hs⟩

end SynchronousBinary.Tsirelson
