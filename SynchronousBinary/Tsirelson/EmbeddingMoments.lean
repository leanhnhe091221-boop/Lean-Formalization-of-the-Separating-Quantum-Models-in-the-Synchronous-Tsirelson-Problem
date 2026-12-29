import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.MatrixProjectionUltralimit
import SynchronousBinary.Approximation

/-! §17. Explicit complex-norm approximations and the diagonal selection for
a countable system of projections with prescribed pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

/-- The complex norm inequality of Theorem 1.2, simultaneously for all
ordered pairs of any finite family. -/
theorem ConnesEmbeddable.approximate {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 0 < k) (P : ι → Matrix (Fin k) (Fin k) A)
    (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : ι → Matrix (Fin r) (Fin r) ℂ, (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (r : ℂ)‖ < ε := by
  classical
  obtain ⟨d, hd, U, _, f, _, hf⟩ := h
  obtain ⟨F,hF⟩ := Amplify.quotient_hom d hd U hk
  let G := F.comp (Amplify.onEntries f)
  let D (n : ℕ) := k * d n
  have hD (n : ℕ) : 0 < D n := Nat.mul_pos hk (hd n)
  choose Q hQ he using fun i =>
    matrixQuotient_projection_lift D (U : Filter ℕ) (G (P i)) ((hP i).map G)
  have hev (i j : ι) : ∀ᶠ n in (U : Filter ℕ),
      ‖(∑ l, τ ((P i * P j) l l)) / k -
        normalizedTrace ((Q i).val n * (Q j).val n)‖ < ε := by
    have ht : matrixSequenceUltratrace D U (Q i * Q j) =
        (∑ l, τ ((P i * P j) l l)) / k := by
      rw [← matrixUltratrace_mk D hD U, map_mul, he, he, ← map_mul]
      change matrixUltratrace D hD U (F (Amplify.onEntries f (P i * P j))) = _
      rw [hF]
      simp only [Amplify.onEntries_apply, hf]
    have hl := matrixSequenceUltratrace_tendsto D hD U (Q i * Q j)
    rw [ht] at hl
    have hu := (Metric.tendsto_nhds.mp hl) ε hε
    filter_upwards [hu] with n hn
    rw [dist_comm, dist_eq_norm] at hn
    exact hn
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun i =>
    Filter.eventually_all.mpr (hev i)).exists
  exact ⟨D n, hD n, fun i => (Q i).val n, fun i => hQ i n, hn⟩

/-- The first step of Lemma 17.1: the countable moment matrix, given only
approximation on its finite principal minors, is realized in a single
tracial matrix ultraproduct. The same dimensions work for all pairs. -/
theorem countable_matrix_limit (m : Moments ℕ)
    (h : ∀ n : ℕ, MatrixApproximable (fun i j : Fin n => m i.val j.val)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : ℕ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, (matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j)).re = m i j := by
  classical
  have hex (n : ℕ) : ∃ d : ℕ, 0 < d ∧ ∃ P : ℕ → CMatrix d, (∀ i, IsStarProjection (P i)) ∧
      ∀ i j : ℕ, i < n → j < n →
        |m i j - (normalizedTrace (P i * P j)).re| < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨d,hd,V,hV,rfl⟩,he⟩ := h n (1 / ((n : ℝ) + 1)) (by positivity)
    let P (i : ℕ) := if h : i < n then V ⟨i,h⟩ else 0
    refine ⟨d,hd,P,?_,?_⟩
    · intro i
      by_cases hi : i < n
      · rw [show P i = V ⟨i,hi⟩ from dif_pos hi]
        exact ⟨(hV _).1,(hV _).2⟩
      · rw [show P i = 0 from dif_neg hi]
        exact ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩
    · intro i j hi hj
      simpa only [P, dif_pos hi, dif_pos hj, normalizedTrace, matrixMoments,
        Complex.div_natCast_re] using he ⟨i,hi⟩ ⟨j,hj⟩
  choose d hd P hP he using hex
  let U := hyperfilter ℕ
  let B (i : ℕ) := boundedProjectionSequence d (fun n => P n i) (fun n => hP n i)
  let G := matrixQuotientStarAlgHom d (U : Filter ℕ)
  refine ⟨d,hd,fun i => G (B i),fun i =>
    (boundedProjectionSequence_isProjection d _ _).map G,?_⟩
  intro i j
  rw [← map_mul]
  apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (matrixSequenceUltratrace_tendsto d hd U (B i * B j)))
  apply Filter.Tendsto.mono_left _ Nat.hyperfilter_le_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε), eventually_gt_atTop i, eventually_gt_atTop j] with n hn hi hj
  change dist (normalizedTrace (P n i * P n j)).re (m i j) < ε
  rw [Real.dist_eq,abs_sub_comm]
  exact (he n i j hi hj).trans hn

/-- Lemma 17.1, applied to a countable list of projection tests in M₃(A). -/
theorem triple_countable_matrix_limit {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ)
    (h : ∀ (n : ℕ) (P : Fin n → Matrix (Fin 3) (Fin 3) A),
      (∀ i, IsStarProjection (P i)) →
        MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re))
    (P : ℕ → Matrix (Fin 3) (Fin 3) A) (hP : ∀ i, IsStarProjection (P i)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : ℕ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, (matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j)).re =
        ((∑ l, τ ((P i * P j) l l)) / 3).re :=
  countable_matrix_limit (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)
    (fun n => h n (fun i => P i.val) (fun i => hP i.val))

end SynchronousBinary.Tsirelson
