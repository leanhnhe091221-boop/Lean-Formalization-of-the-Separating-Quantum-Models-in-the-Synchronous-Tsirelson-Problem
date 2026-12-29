import SynchronousBinary.Tsirelson.UnbalancedFaceSum
import SynchronousBinary.Tsirelson.UnbalancedFaceExtreme
import SynchronousBinary.Tsirelson.UnbalancedLimitComplement
import SynchronousBinary.Tsirelson.Unbalanced

/-! Attainment in Theorem 1.3(i). The reverse scalar-sum recursion shows
that the desired diagonal is a vertex of the diagonal image of (3.10).
This argument is independent of the necessity argument of §3.4. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open ScalarQuad
set_option maxHeartbeats 1000000

theorem atStep_endpoint {d : ℕ} (x : ℝ) (hx : x = 0 ∨ x = 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, atStep d y ≤ atStep d x) ∨
    (∀ y ∈ Set.Icc (0 : ℝ) 1, atStep d x ≤ atStep d y) := by
  by_cases h : Even d
  · rcases hx with rfl | rfl
    · left
      intro y hy
      simp only [atStep, h, if_true]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left hy.1 _) (by positivity)) _
    · right
      intro y hy
      simp only [atStep, h, if_true]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left hy.2 _) (by positivity)) _
  · rcases hx with rfl | rfl
    · right
      intro y hy
      simp only [atStep, if_neg h]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hy.1 _) (by positivity)) _
    · left
      intro y hy
      simp only [atStep, if_neg h]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 _) (by positivity)) _

/-- An extreme point of (3.10) for each initial placement of the zero. -/
theorem extreme_atStep {d : ℕ} (hd : 0 < d) (j : Fin 4) :
    ∃ m ∈ (D 4).extremePoints ℝ, (∀ i, m i i = atStep d (if i = j then 0 else 1)) ∧
      (∑ i, ∑ k, m i k) = (2 + 1 / (d : ℝ))^2 := by
  obtain ⟨r⟩ := start_iterate hd j
  apply extreme_scalar_face r.moments r.sum_diag
  intro i
  rcases atStep_endpoint (d := d) (if i = j then 0 else 1)
      (by split <;> simp) with hu | hl
  · left
    rintro m ⟨R⟩ hdiag hsum
    obtain ⟨x,hx,he⟩ := atStep_range hd (ofNormal R hdiag hsum) i
    exact he.le.trans (hu x hx)
  · right
    rintro m ⟨R⟩ hdiag hsum
    obtain ⟨x,hx,he⟩ := atStep_range hd (ofNormal R hdiag hsum) i
    exact (hl x hx).trans he.ge

theorem MarginalPattern.endpoints {t : Fin 4 → ℝ} {d : ℕ} (hp : MarginalPattern t d) :
    ∃ j : Fin 4, ∀ i : Fin 4,
      let u := atStep d (if i = j then 0 else 1)
      t i = u ∨ t i = 1-u := by
  rcases hp with ⟨ho,ht⟩ | ⟨he,_,j,hj,ht⟩
  · refine ⟨0, fun i => ?_⟩
    simp only [atStep, if_neg (Nat.not_even_iff_odd.mpr ho)]
    by_cases hi : i = 0
    · rw [if_pos hi]
      rcases ht i with hp | hn
      · right; rw [hp]; ring
      · left; rw [hn]; ring
    · rw [if_neg hi]
      rcases ht i with hp | hn
      · left; rw [hp]; ring
      · right; rw [hn]; ring
  · refine ⟨j, fun i => ?_⟩
    simp only [atStep, if_pos he]
    by_cases hi : i = j
    · subst i
      rw [if_pos rfl]
      rcases hj with hp | hn
      · left; rw [hp]; ring
      · right; rw [hn]; ring
    · left; rw [if_neg hi, ht i hi]; ring

/-- Every prescribed unbalanced diagonal is attained by an extreme point of D(4). -/
theorem MarginalPattern.attained {t : Fin 4 → ℝ} {d : ℕ} (hp : MarginalPattern t d) :
    ∃ m ∈ (D 4).extremePoints ℝ, ∀ i, m i i = t i := by
  classical
  have hd : 0 < d := by
    rcases hp with ⟨⟨k,hk⟩,_⟩ | ⟨_,h,_⟩ <;> omega
  obtain ⟨j,hj⟩ := hp.endpoints
  obtain ⟨m,hm,ht,_⟩ := extreme_atStep hd j
  let b (i : Fin 4) := decide (t i = m i i)
  refine ⟨_,complementMoments_extreme_D b hm,fun i => ?_⟩
  rw [complementMoments_diagonal]
  by_cases hi : t i = m i i
  · simp [b,hi]
  · simp only [b,decide_eq_true_eq,if_neg hi]
    rw [ht]
    exact ((hj i).resolve_left (by rw [← ht]; exact hi)).symm

end SynchronousBinary.Tsirelson
