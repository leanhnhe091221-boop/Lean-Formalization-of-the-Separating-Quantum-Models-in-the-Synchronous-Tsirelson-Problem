import SynchronousBinary.Tsirelson.UnbalancedClassification
import SynchronousBinary.Tsirelson.UnbalancedFace
import SynchronousBinary.Tsirelson.BalancedSemialgebraic
import SynchronousBinary.Tsirelson.BalancedRank

/-! The full list of attainable extreme diagonals, and the discrete set
of their squared distances to the balanced diagonal. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

/-- The unbalanced diagonals in Theorem 1.3(i), in both directions. -/
theorem unbalanced_extreme_marginals (t : Fin 4 → ℝ) (hne : ∃ i, t i ≠ 1/2) :
    t ∈ extremeMarginals ↔ ∃ d : ℕ, 0 < d ∧ MarginalPattern t d := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨d, hd, _, _, hp, _⟩ := unbalanced_extreme_classification hm hne
    exact ⟨d, hd, hp⟩
  · rintro ⟨d, _, hp⟩
    obtain ⟨m, hm, he⟩ := hp.attained
    exact ⟨m, hm, funext he⟩

theorem extreme_diagonals_not_semialgebraic : ¬ SemialgebraicIn id extremeMarginals :=
  extreme_marginals_not_semialgebraic unbalanced_extreme_marginals

theorem balanced_diagonal_attained : (fun _ : Fin 4 => (1 : ℝ)/2) ∈ extremeMarginals := by
  let x : Fin 4 → ℝ := ![1, 0, 3/5, 1]
  let y : Fin 4 → ℝ := ![0, 1, 4/5, 0]
  let m : Moments (Fin 4) := fun i j => (1 + x i * x j + y i * y j)/4
  have hu : ∀ i, x i ^ 2 + y i ^ 2 = 1 := by intro i; fin_cases i <;> norm_num [x,y]
  have hd (i) : m i i = 1/2 := by dsimp [m]; linarith only [hu i]
  refine ⟨m, (balanced_extreme_iff hd).mpr ⟨x, y, hu, ?_, ?_⟩, funext hd⟩
  · intro i j; dsimp [m]; ring
  · refine ⟨0, 1, 2, ?_, ?_, ?_⟩
    · change (1 : ℝ) * 1 - 0 * 0 ≠ 0
      norm_num
    · change (3/5 : ℝ) * 1 - 4/5 * 0 ≠ 0
      norm_num
    · change (1 : ℝ) * (4/5) - 0 * (3/5) ≠ 0
      norm_num

theorem MarginalPattern.radius {t : Fin 4 → ℝ} {d : ℕ} (hp : MarginalPattern t d) :
    ∑ i, (t i - 1/2)^2 = 1/(d : ℝ)^2 := by
  rcases hp with ⟨_, h⟩ | ⟨_, _, j, hj, h⟩
  · have he (i) : (t i - 1/2)^2 = (1/(2*(d : ℝ)))^2 := by
      rcases h i with hi | hi <;> rw [hi] <;> ring
    simp_rw [he]
    rw [Fin.sum_univ_four]
    ring
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hij => by simp [h i hij])]
    rcases hj with he | he <;> rw [he] <;> ring

theorem pattern_at_size {d : ℕ} (hd : 0 < d) : ∃ t : Fin 4 → ℝ, MarginalPattern t d := by
  rcases Nat.even_or_odd d with he | ho
  · have hd2 : 2 ≤ d := by obtain ⟨n,hn⟩ := he; omega
    exact ⟨fun i => if i = 0 then 1/2 + 1/d else 1/2,
      Or.inr ⟨he, hd2, 0, Or.inl (if_pos rfl), fun _ h => if_neg h⟩⟩
  · exact ⟨fun _ => 1/2 + 1/(2*d), Or.inl ⟨ho, fun _ => Or.inl rfl⟩⟩

/-- The one-dimensional image used in the proof of Corollary 3.4. -/
theorem extreme_radii :
    (fun m : Moments (Fin 4) => ∑ i, (m i i - 1/2)^2) '' (D 4).extremePoints ℝ =
      {r : ℝ | r = 0 ∨ ∃ d : ℕ, 0 < d ∧ r = 1/(d : ℝ)^2} := by
  ext r
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases h : ∀ i, m i i = 1/2
    · exact Or.inl (by simp [h])
    · push Not at h
      obtain ⟨d, hd, _, he⟩ := unbalanced_extreme_realization hm h
      exact Or.inr ⟨d, hd, he⟩
  · rintro (rfl | ⟨d, hd, rfl⟩)
    · obtain ⟨m, hm, he⟩ := balanced_diagonal_attained
      have h (i) : m i i = 1/2 := congrFun he i
      exact ⟨m, hm, by simp [h]⟩
    · obtain ⟨t, hp⟩ := pattern_at_size hd
      obtain ⟨m, hm, h⟩ := hp.attained
      refine ⟨m, hm, ?_⟩
      simp only [h, hp.radius]

end SynchronousBinary.Tsirelson
