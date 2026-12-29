import SynchronousBinary.Tsirelson
open SynchronousBinary SynchronousBinary.Tsirelson SynchronousBinary.QuantumCorrelations
open Filter SynchronousBinary.MatrixAnalysis SynchronousBinary.Tsirelson.FourSubspaces
open SynchronousBinary.Tsirelson.Recovery SynchronousBinary.Tsirelson.Weighted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TsirelsonVerification

/- Four -/

theorem paper_exact_four :
    Exact 4 :=
  by exact @SynchronousBinary.Tsirelson.exact_four

theorem paper_equality_le_four :
    ∀ {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4),
    Cq n = Cqa n ∧ Cqa n = Cqc n :=
  by exact @SynchronousBinary.Tsirelson.equality_le_four

theorem paper_extreme_has_matrix :
    ∀ {M : Moments (Fin 4)} (hm : M ∈ (D 4).extremePoints ℝ),
    MatrixRealizable M :=
  by exact @SynchronousBinary.Tsirelson.extreme_has_matrix

theorem paper_closed_iff_le_four :
    ∀ (n : ℕ) (hn : 1 ≤ n),
    Cq n = Cqa n ↔ n ≤ 4 :=
  by exact @SynchronousBinary.Tsirelson.closed_iff_le_four

theorem paper_dichotomy_iff_not_E_five :
    Dichotomy ↔ ¬ E 5 :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_iff_not_E_five

theorem paper_dichotomy_of_cycle_reduction :
    ∀ (h : CycleReduction),
    Dichotomy :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_of_cycle_reduction

/- Extreme -/

theorem paper_theorem_1_3 :
    (∀ M ∈ (D 4).extremePoints ℝ, MatrixRealizable M) ∧
    (∀ M ∈ (D 4).extremePoints ℝ, (∃ i, M i i ≠ 1/2) →
      ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
        (d : ℝ) = (Real.sqrt (∑ i, (M i i - 1/2)^2))⁻¹ ∧
        MarginalPattern (fun i => M i i) d ∧
        ∀ e : ℕ, 0 < e → M ∈ fixedSizeMoments (Fin 4) e → d ∣ e ∧ d ≤ e) ∧
    (∀ t : Fin 4 → ℝ, (∃ i, t i ≠ 1/2) →
      (t ∈ extremeMarginals ↔ ∃ d : ℕ, 0 < d ∧ MarginalPattern t d)) ∧
    (∀ m : Moments (Fin 4), (∀ i, m i i = 1/2) →
      (m ∈ (D 4).extremePoints ℝ ↔
        ∃ x y : Fin 4 → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = 1) ∧
          (∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) ∧ ThreeLines x y)) ∧
    (∀ m : Moments (Fin 4), (∀ i, m i i = 1/2) → m ∈ (D 4).extremePoints ℝ →
      IsLeast {d : ℕ | 0 < d ∧ m ∈ fixedSizeMoments (Fin 4) d} 2) :=
  by exact @SynchronousBinary.Tsirelson.theorem_1_3

/- Endpoints -/

theorem paper_approximation_le_four :
    ∀ {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4),
    Cqa n = Cqc n :=
  by exact @SynchronousBinary.Tsirelson.approximation_le_four

theorem paper_equality_le_three :
    ∀ {n : ℕ} (hn : 1 ≤ n) (h3 : n ≤ 3),
    Cq n = Cqa n ∧ Cqa n = Cqc n :=
  by exact @SynchronousBinary.Tsirelson.equality_le_three

theorem paper_nonclosure_ge_five :
    ∀ {n : ℕ} (h : 5 ≤ n),
    Cq n ⊂ Cqa n :=
  by exact @SynchronousBinary.Tsirelson.nonclosure_ge_five

theorem paper_not_E_six :
    ¬ E 6 :=
  by exact @SynchronousBinary.Tsirelson.not_E_six

theorem paper_separation_ge_six :
    ∀ {n : ℕ} (hn : 6 ≤ n),
    Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n :=
  by exact @SynchronousBinary.Tsirelson.separation_ge_six

theorem paper_obstruction_first_limit :
    ¬ Recovery.FirstLimitTransfer :=
  by exact @SynchronousBinary.Tsirelson.obstruction_first_limit

theorem paper_obstruction_povm :
    ¬ Recovery.POVMTransfer :=
  by exact @SynchronousBinary.Tsirelson.obstruction_povm

theorem paper_no_cycle_of_recovery :
    ∀ (h : C → Recovery.FirstLimitTransfer),
    ¬ C :=
  by exact @SynchronousBinary.Tsirelson.no_cycle_of_recovery

theorem paper_no_five_of_reduction :
    ∀ (h : CycleReduction),
    ¬ E 5 :=
  by exact @SynchronousBinary.Tsirelson.no_five_of_reduction

theorem paper_rational_gap_of_reduction :
    ∀ (h : CycleReduction),
    ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m :=
  by exact @SynchronousBinary.Tsirelson.rational_gap_of_reduction

theorem paper_dichotomy_iff :
    Dichotomy ↔ Exact 4 ∧ ¬ E 5 :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_iff

/- Embedding -/

theorem paper_connes_embeddable_five :
    ∀ {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ),
    AmplificationTest τ 5 :=
  by exact @SynchronousBinary.Tsirelson.connes_embeddable_five

/- EmbeddingMoments -/

theorem paper_ConnesEmbeddable_approximate :
    ∀ {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 0 < k) (P : ι → Matrix (Fin k) (Fin k) A)
    (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0 < ε),
    ∃ r : ℕ, 0 < r ∧ ∃ Q : ι → Matrix (Fin r) (Fin r) ℂ, (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (r : ℂ)‖ < ε :=
  by exact @SynchronousBinary.Tsirelson.ConnesEmbeddable.approximate

theorem paper_countable_matrix_limit :
    ∀ (m : Moments ℕ)
    (h : ∀ n : ℕ, MatrixApproximable (fun i j : Fin n => m i.val j.val)),
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : ℕ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, (matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j)).re = m i j :=
  by exact @SynchronousBinary.Tsirelson.countable_matrix_limit

theorem paper_triple_countable_matrix_limit :
    ∀ {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ)
    (h : ∀ (n : ℕ) (P : Fin n → Matrix (Fin 3) (Fin 3) A),
      (∀ i, IsStarProjection (P i)) →
        MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re))
    (P : ℕ → Matrix (Fin 3) (Fin 3) A) (hP : ∀ i, IsStarProjection (P i)),
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : ℕ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, (matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j)).re =
        ((∑ l, τ ((P i * P j) l l)) / 3).re :=
  by exact @SynchronousBinary.Tsirelson.triple_countable_matrix_limit

/- Nonclosure -/

theorem paper_five_limit_moments :
    ∀ {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1),
    ∃ m : Moments (Fin 5), MatrixApproximable m ∧
      ∑ i, m i i = 2 + x ∧ ∑ i, ∑ j, m i j = (2 + x) ^ 2 :=
  by exact @SynchronousBinary.Tsirelson.five_limit_moments

theorem paper_five_nonclosure_moments :
    ∃ m ∈ closure (Dfin 5), m ∉ Dfin 5 :=
  by exact @SynchronousBinary.Tsirelson.five_nonclosure_moments

theorem paper_five_nonclosure :
    Cq 5 ⊂ Cqa 5 :=
  by exact @SynchronousBinary.Tsirelson.five_nonclosure

/- Moments -/

theorem paper_proposition_2_1 :
    ∀ {ι : Type} [Fintype ι],
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (finiteNormalTracialMomentSet ι) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p∈closure {q : Table ι | FiniteTensorRealizable q} ∧ ∀ i a b, a≠b → p i i a b=0}
      (closure (finiteNormalTracialMomentSet ι)) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | CommutingRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (normalTracialMomentSet ι) ∧
    (∀ p : Table ι,
      (FiniteTensorRealizable p ∨ p∈closure {q : Table ι | FiniteTensorRealizable q} ∨ CommutingRealizable p) →
      (∀ i a b, a≠b → p i i a b=0) → binaryTable (tableMoments p)=p) ∧
    (∀ m : Moments ι, tableMoments (binaryTable m)=m) ∧
    (∀ (p q : Table ι) (t : ℝ), tableMoments (t • p+(1-t) • q)=
      t • tableMoments p+(1-t) • tableMoments q) ∧
    (∀ (m n : Moments ι) (t : ℝ), binaryTable (t • m+(1-t) • n)=
      t • binaryTable m+(1-t) • binaryTable n) ∧
    Convex ℝ (finiteNormalTracialMomentSet ι) ∧ Convex ℝ (normalTracialMomentSet ι) ∧
    IsCompact (normalTracialMomentSet ι) ∧
    closure (finiteNormalTracialMomentSet ι)=closure {m : Moments ι | MatrixRealizable m} :=
  by exact @SynchronousBinary.Tsirelson.proposition_2_1

theorem paper_E_iff_eq :
    ∀ (n : ℕ),
    E n ↔ Cqa n = Cqc n :=
  by exact @SynchronousBinary.Tsirelson.E_iff_eq

theorem paper_E_iff_density :
    ∀ (n : ℕ),
    E n ↔ closure (Dfin n) = D n :=
  by exact @SynchronousBinary.Tsirelson.E_iff_density

theorem paper_exact_iff_eq :
    ∀ (n : ℕ),
    Exact n ↔ Cq n = Cqc n :=
  by exact @SynchronousBinary.Tsirelson.exact_iff_eq

theorem paper_E_four :
    E 4 :=
  by exact @SynchronousBinary.Tsirelson.E_four

theorem paper_lemma_3_1 :
    closure (Dfin 4) = D 4 :=
  by exact @SynchronousBinary.Tsirelson.lemma_3_1

/- Small -/

theorem paper_exact_one :
    Exact 1 :=
  by exact @SynchronousBinary.Tsirelson.exact_one

theorem paper_exact_two :
    Exact 2 :=
  by exact @SynchronousBinary.Tsirelson.exact_two

theorem paper_exact_three :
    Exact 3 :=
  by exact @SynchronousBinary.Tsirelson.exact_three

theorem paper_three_hull_characterization :
    D 3 = threeHull :=
  by exact @SynchronousBinary.Tsirelson.three_hull_characterization

/- UnbalancedClassification -/

theorem paper_generic_stationary_stability :
    ∀ (D : ℕ),
    ∃ Ω : Set (Fin 6 → ℝ), IsOpen Ω ∧ Dense Ω ∧
      ∀ k : ℕ, 0 < k → k ≤ D → ∀ a ∈ Ω, ∀ P : Fin 4 → CMatrix k,
      (∀ i, IsMatrixProjection (P i)) → IrreducibleFour P → StationaryFour a P →
      (∑ i, (P i).rank) < 2 * k →
      Stable (fun i => LinearMap.range (P i).mulVecLin) ∧
        ∑ i, (((P i).rank : ℝ) - (k : ℝ)/2)^2 = 1 :=
  by exact @SynchronousBinary.Tsirelson.generic_stationary_stability

theorem paper_generic_four_rank :
    GenericFourRank :=
  by exact @SynchronousBinary.Tsirelson.generic_four_rank

theorem paper_unbalanced_extreme_realization :
    ∀ {M : Moments (Fin 4)}
    (hm : M ∈ (D 4).extremePoints ℝ) (hne : ∃ i, M i i ≠ 1 / 2),
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      ∑ i, (M i i - 1 / 2)^2 = 1 / (d : ℝ)^2 :=
  by exact @SynchronousBinary.Tsirelson.unbalanced_extreme_realization

theorem paper_unbalanced_extreme_classification :
    ∀ {M : Moments (Fin 4)}
    (hm : M ∈ (D 4).extremePoints ℝ) (hne : ∃ i, M i i ≠ 1 / 2),
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      (d : ℝ) = (Real.sqrt (∑ i, (M i i - 1 / 2)^2))⁻¹ ∧
      MarginalPattern (fun i => M i i) d ∧
      ∀ D : ℕ, 0 < D → M ∈ fixedSizeMoments (Fin 4) D → d ∣ D ∧ d ≤ D :=
  by exact @SynchronousBinary.Tsirelson.unbalanced_extreme_classification

/- UnbalancedFace -/

theorem paper_MarginalPattern_attained :
    ∀ {t : Fin 4 → ℝ} {d : ℕ} (hp : MarginalPattern t d),
    ∃ m ∈ (D 4).extremePoints ℝ, ∀ i, m i i = t i :=
  by exact @SynchronousBinary.Tsirelson.MarginalPattern.attained

/- UnbalancedFaceSum -/

theorem paper_four_scalar_sum_moments :
    ∀ {d : ℕ} (hd : 0 < d),
    ∃ m ∈ D 4, (∑ i, m i i) = 2 + 1 / (d : ℝ) ∧
      (∑ i, ∑ j, m i j) = (2 + 1 / (d : ℝ))^2 :=
  by exact @SynchronousBinary.Tsirelson.four_scalar_sum_moments

/- BalancedRank -/

theorem paper_balanced_extreme_iff :
    ∀ {m : Moments (Fin 4)} (hd : ∀ i, m i i = 1/2),
    m ∈ (D 4).extremePoints ℝ ↔
    ∃ x y : Fin 4 → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = 1) ∧
      (∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) ∧ ThreeLines x y :=
  by exact @SynchronousBinary.Tsirelson.balanced_extreme_iff

theorem paper_balanced_extreme_least_size :
    ∀ {m : Moments (Fin 4)} (hd : ∀ i, m i i = 1/2)
    (hm : m ∈ (D 4).extremePoints ℝ),
    IsLeast {d : ℕ | 0 < d ∧ m ∈ fixedSizeMoments (Fin 4) d} 2 :=
  by exact @SynchronousBinary.Tsirelson.balanced_extreme_least_size

/- UnbalancedMarginals -/

theorem paper_unbalanced_extreme_marginals :
    ∀ (t : Fin 4 → ℝ) (hne : ∃ i, t i ≠ 1/2),
    t ∈ extremeMarginals ↔ ∃ d : ℕ, 0 < d ∧ MarginalPattern t d :=
  by exact @SynchronousBinary.Tsirelson.unbalanced_extreme_marginals

theorem paper_extreme_radii :
    (fun m : Moments (Fin 4) => ∑ i, (m i i - 1/2)^2) '' (D 4).extremePoints ℝ =
      {r : ℝ | r = 0 ∨ ∃ d : ℕ, 0 < d ∧ r = 1/(d : ℝ)^2} :=
  by exact @SynchronousBinary.Tsirelson.extreme_radii

/- BalancedSpectrum -/

theorem paper_corollary_3_4 :
    ¬ SemialgebraicIn fourCoordinates (D 4) :=
  by exact @SynchronousBinary.Tsirelson.corollary_3_4

/- Gaps -/

theorem paper_pair_finite_gap :
    ∃ t : ℝ, 0 < t ∧ HasFiniteGap (pairObjective t) :=
  by exact @SynchronousBinary.Tsirelson.pair_finite_gap

theorem paper_five_cycle_gap_of_splitting :
    ∀ (hs : PentagonSplitting),
    HasFiniteGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.five_cycle_gap_of_splitting

theorem paper_reduction_of_split_and_transfer :
    ∀ (hs : PentagonSplitting) (hc : E 5 → C),
    CycleReduction :=
  by exact @SynchronousBinary.Tsirelson.reduction_of_split_and_transfer

theorem paper_dichotomy_of_split_and_transfer :
    ∀ (hs : PentagonSplitting) (hc : E 5 → C),
    Dichotomy :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_of_split_and_transfer

theorem paper_corollary_1_5_of_split_and_transfer :
    ∀ (hs : PentagonSplitting) (hc : E 5 → C),
    (∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m) ∧ HasFiniteGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.corollary_1_5_of_split_and_transfer

/- RecoveryCycle -/

theorem paper_shifted_cycle_of_C :
    ∀ (h : C),
    QuadraticTransfer Split.Cycle.M :=
  by exact @SynchronousBinary.Tsirelson.shifted_cycle_of_C

theorem paper_comparison_of_doubled :
    ∀ (h : QuadraticTransfer SplitPentagon),
    PairComparison :=
  by exact @SynchronousBinary.Tsirelson.comparison_of_doubled

theorem paper_comparison_of_cycle :
    ∀ (hs : PentagonSplitting) (h : C),
    PairComparison :=
  by exact @SynchronousBinary.Tsirelson.comparison_of_cycle

theorem paper_all_E_of_cycle :
    ∀ (hs : PentagonSplitting) (h : C) (n : ℕ) (hn : 0 < n),
    E n :=
  by exact @SynchronousBinary.Tsirelson.all_E_of_cycle

theorem paper_not_pair_comparison :
    ¬ PairComparison :=
  by exact @SynchronousBinary.Tsirelson.not_pair_comparison

theorem paper_not_doubled_comparison :
    ¬ QuadraticTransfer SplitPentagon :=
  by exact @SynchronousBinary.Tsirelson.not_doubled_comparison

theorem paper_not_cycle_of_splitting :
    ∀ (hs : PentagonSplitting),
    ¬ C :=
  by exact @SynchronousBinary.Tsirelson.not_cycle_of_splitting

/- RecoveryPOVM -/

theorem paper_matrix_limit_of_approximable :
    ∀ {I : Type} [Fintype I] (M : Moments I)
    (h : MatrixPOVMApproximable M),
    MatrixLimitPOVM (fun i j => (M i j : ℂ)) :=
  by exact @SynchronousBinary.Tsirelson.matrix_limit_of_approximable

theorem paper_exact_povm_of_pair_comparison :
    ∀ (H : PairComparison)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1),
    MatrixLimitPOVM (fun i j => τ (T i * T j)) :=
  by exact @SynchronousBinary.Tsirelson.exact_povm_of_pair_comparison

theorem paper_exact_povm_of_cycle :
    ∀ (hsplit : PentagonSplitting) (h : C)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1),
    MatrixLimitPOVM (fun i j => τ (T i * T j)) :=
  by exact @SynchronousBinary.Tsirelson.exact_povm_of_cycle

/- DualWitness -/

theorem paper_lemma_16_2 :
    ∀ (M : Fin 5 → Fin 5 → ℝ) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (hfail : ¬ C),
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 ∧ (∀ a b, τ (a*b) = τ (b*a)) ∧ (∀ a, τ (star a*a) = 0 → a = 0) ∧
      VonNeumannProjection.NormalOnPositive N τ ∧
      (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
      ∃ (Z : Fin 5 → N.toStarSubalgebra) (η : ℝ),
        (∀ i, IsSelfAdjoint (Z i)) ∧ (∑ i, Z i) = 0 ∧ 0 < η ∧
        ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Z' : Fin 5 → Dual.Limit d),
          Dual.Matches τ Z d hd Z' → (∑ i, Z' i) = 0 →
          Dual.trScore τ M Z + η ≤
            Dual.trScore (MatrixAnalysis.matrixUltratrace d hd (Filter.hyperfilter ℕ)) M Z' :=
  by exact @SynchronousBinary.Tsirelson.lemma_16_2

/- RecoveryTransfer -/

theorem paper_first_limit_of_pair_comparison :
    ∀ (H : PairComparison),
    FirstLimitTransfer :=
  by exact @SynchronousBinary.Tsirelson.first_limit_of_pair_comparison

theorem paper_povm_of_pair_comparison :
    ∀ (H : PairComparison),
    POVMTransfer :=
  by exact @SynchronousBinary.Tsirelson.povm_of_pair_comparison

theorem paper_all_E_of_pair_comparison :
    ∀ (H : PairComparison) (n : ℕ) (hn : 0 < n),
    E n :=
  by exact @SynchronousBinary.Tsirelson.all_E_of_pair_comparison

/- Recovery -/

theorem paper_all_E_of_first_limit :
    ∀ (H : Recovery.FirstLimitTransfer) (h : ℕ) (hh : 0 < h),
    E h :=
  by exact @SynchronousBinary.Tsirelson.all_E_of_first_limit

/- RecoveryMoments -/

theorem paper_all_E_of_povm_transfer :
    ∀ (H : Recovery.POVMTransfer) (h : ℕ) (hh : 0 < h),
    E h :=
  by exact @SynchronousBinary.Tsirelson.all_E_of_povm_transfer

/- Cycle -/

theorem paper_cycle_from_cstar :
    ∀ {n : ℕ} [NeZero n] {w : Fin n → ℝ} (h : CycleTransfer w)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a)),
    Transfers τ.toLinearMap w :=
  by exact @SynchronousBinary.Tsirelson.cycle_from_cstar

theorem paper_cycle_odd_weights :
    ∀ {n : ℕ} [NeZero n] (hn : Odd n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i),
    CycleTransfer w ↔ CycleTransfer (fun _ : Fin n => 1) :=
  by exact @SynchronousBinary.Tsirelson.cycle_odd_weights

/- EmbeddingOrientation -/

theorem paper_triple_complex_representation :
    ∀ {A Γ : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] [Monoid Γ] [Countable Γ]
    (ρ : Γ →* unitary A) (z : Γ) (hz : ∀ u, z*u=u*z)
    (hρ : (ρ z).val = Complex.I • (1 : A))
    (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) (hs : ∀ x, τ (star x) = star (τ x))
    (ha : ∀ (n : ℕ) (P : Fin n → SpectralTest.M3 A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)),
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : Orientation.MQ d (hyperfilter ℕ)) (V : Γ → Orientation.MQ d (hyperfilter ℕ)),
      IsStarProjection Q ∧ matrixUltratrace d hd (hyperfilter ℕ) Q = 1/6 ∧ V 1 = Q ∧
      (∀ u, Corners.Arrow Q Q (V u)) ∧ (∀ u v, V (u*v) = V u * V v) ∧
      ∀ u, 6 * matrixUltratrace d hd (hyperfilter ℕ) (V u) = τ (ρ u).val :=
  by exact @SynchronousBinary.Tsirelson.triple_complex_representation

/- SpectralInfima -/

theorem paper_spectral_test_of_estimates :
    ∀ {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hv : ClusterVariation K) (hs : PentagonSplitting),
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) :=
  by exact @SynchronousBinary.Tsirelson.spectral_test_of_estimates

/- Reduction -/

theorem paper_cycle_of_clusters :
    ∀ (M : Dual.Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (h : OrderedClusters M),
    C :=
  by exact @SynchronousBinary.Tsirelson.cycle_of_clusters

theorem paper_cycle_of_variation :
    ∀ {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hr : ResponseLimits K) (hv : ClusterVariation K),
    C :=
  by exact @SynchronousBinary.Tsirelson.cycle_of_variation

theorem paper_reduction_of_estimates :
    ∀ {K : Moments (Fin 4)}
    (hs : Split.CornerEstimate Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K),
    CycleReduction :=
  by exact @SynchronousBinary.Tsirelson.reduction_of_estimates

theorem paper_dichotomy_of_estimates :
    ∀ {K : Moments (Fin 4)}
    (hs : Split.CornerEstimate Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K),
    Dichotomy :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_of_estimates

/- WeightedInfimumApplications -/

theorem paper_pair_infimum_gap :
    ∃ t : ℝ, 0 < t ∧ FiniteInfimumGap (pairObjective t) :=
  by exact @SynchronousBinary.Tsirelson.pair_infimum_gap

theorem paper_five_cycle_infimum_gap_of_splitting :
    ∀ (hs : PentagonSplitting),
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.five_cycle_infimum_gap_of_splitting

/- Consequences -/

theorem paper_rational_separation_iff :
    RationalSeparation ↔ ¬ E 5 :=
  by exact @SynchronousBinary.Tsirelson.rational_separation_iff

theorem paper_dichotomy_iff_rational_separation :
    Dichotomy ↔ RationalSeparation :=
  by exact @SynchronousBinary.Tsirelson.dichotomy_iff_rational_separation

theorem paper_cycle_infima_iff :
    C ↔ PentagonInfima :=
  by exact @SynchronousBinary.Tsirelson.cycle_infima_iff

theorem paper_five_gap_iff :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) ↔ ¬ C :=
  by exact @SynchronousBinary.Tsirelson.five_gap_iff

theorem paper_cycle_reduction_iff :
    CycleReduction ↔ RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.cycle_reduction_iff

theorem paper_introduction_of_estimates :
    ∀ {K : Moments (Fin 4)}
    (ha : Split.FrameAlignment Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K),
    Dichotomy ∧ (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) ∧
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.introduction_of_estimates

/- MainTheorems -/

theorem paper_factor_five_tests :
    FactorFiveTests :=
  by exact @SynchronousBinary.Tsirelson.factor_five_tests

theorem paper_not_E_five :
    ¬ E 5 :=
  by exact @SynchronousBinary.Tsirelson.not_E_five

theorem paper_theorem_1_1 :
    Dichotomy :=
  by exact @SynchronousBinary.Tsirelson.theorem_1_1

theorem paper_theorem_1_2 :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : VonNeumannProjection.NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra),
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  by exact @SynchronousBinary.Tsirelson.theorem_1_2

theorem paper_theorem_1_4 :
    (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) :=
  by exact @SynchronousBinary.Tsirelson.theorem_1_4

theorem paper_corollary_1_5 :
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.corollary_1_5

/- SplitAssembly -/

theorem paper_pentagon_splitting :
    PentagonSplitting :=
  by exact @SynchronousBinary.Tsirelson.pentagon_splitting

theorem paper_theorem_5_1_v2 :
    ∀ (h : C),
    PairComparison :=
  by exact @SynchronousBinary.Tsirelson.theorem_5_1_v2

theorem paper_all_E_of_C :
    ∀ (h : C) (n : ℕ) (hn : 0 < n),
    E n :=
  by exact @SynchronousBinary.Tsirelson.all_E_of_C

theorem paper_not_C :
    ¬ C :=
  by exact @SynchronousBinary.Tsirelson.not_C

/- SplitAssemblyGeneral -/
open SynchronousBinary.Tsirelson.Split Matrix in

theorem paper_lemma_5_2 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {s x y : ι → ℝ} (h : Frame M s x y),
    (Split.D M x y).PosSemidef ∧
    (∀ f, Split.D M x y *ᵥ f = 0 ↔ ∃ a : ℝ, f = a • s) ∧
    R M x y *ᵥ s = 0 ∧
    (H M s x y).PosSemidef ∧ (S M s x y).PosSemidef ∧
    (QuadraticTransfer M → QuadraticTransfer (S M s x y)) :=
  by exact @SynchronousBinary.Tsirelson.lemma_5_2

/- PentagonConsequences -/

theorem paper_proposition_6_1 :
    ∀ (h : C)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1),
    MatrixLimitPOVM (fun i j => τ (T i * T j)) :=
  by exact @SynchronousBinary.Tsirelson.proposition_6_1

theorem paper_corollary_6_2 :
    ∀ (h : PentagonInfima) (n : ℕ) (hn : 1 ≤ n),
    E n :=
  by exact @SynchronousBinary.Tsirelson.corollary_6_2

theorem paper_corollary_1_5_cycle :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  by exact @SynchronousBinary.Tsirelson.corollary_1_5_cycle

theorem paper_odd_weighted_gap :
    ∀ {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : Odd n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i),
    FiniteInfimumGap (cycleObjective w) :=
  by exact @SynchronousBinary.Tsirelson.odd_weighted_gap

theorem paper_corollary_18_1_ge_four :
    ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i),
    (SameInfima (cycleObjective w) ↔ Even n) ∧
    (Odd n → FiniteInfimumGap (cycleObjective w)) :=
  by exact @SynchronousBinary.Tsirelson.corollary_18_1_ge_four

/- EmbeddingConclusion -/

theorem paper_cycle_of_E_five :
    ∀ (h5 : E 5),
    C :=
  by exact @SynchronousBinary.Tsirelson.cycle_of_E_five

/- PentagonalModes -/
open SynchronousBinary.Tsirelson.AppendixB in
open scoped Matrix in

theorem paper_lemma_16_1 :
    ∃ (ω : Fin 4 → ℝ) (v : Fin 4 → ℤ → ℝ) (t : Fin 5 → ℝ) (U : AppendixB.Phys),
      StrictMono ω ∧ (∀ j, Band.SimpleMode (ω j) (v j)) ∧
      (∀ j, |ω j - printedMode j| < 1 / 10^6) ∧
      StrictMono t ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * centeredK (centralMatrix v) * U = Matrix.diagonal (fun i => t (order i)) ∧
      ∀ i, Dual.diff (physicalPolar (centralMatrix v) U) i (i+2) < -(67/1000) ∧
        |-Dual.diff (physicalPolar (centralMatrix v) U) i (i+2) -
          (printedMid i : ℝ)/scale| < 1/10^6 :=
  by exact @SynchronousBinary.Tsirelson.lemma_16_1

/- EmbeddingCriterion -/

theorem paper_lemma_17_1_vonNeumann :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (hn : VonNeumannProjection.NormalOnPositive M τ) (hsep : SeparablePredual M.toStarSubalgebra)
    (ha : TripleTest τ),
    ConnesEmbeddable τ :=
  by exact @SynchronousBinary.Tsirelson.lemma_17_1_vonNeumann

/- SpectralConclusion -/

theorem paper_spectral_test :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) :=
  by exact @SynchronousBinary.Tsirelson.spectral_test

/- RationalQuadratic -/

theorem paper_quadratic_spectral_infima :
    ∀ (p : Polynomial ℚ) (hp : p.natDegree ≤ 2)
    (c : UpperEntry (Fin 4) → ℚ),
    sInf (tracialSpectralValues p c) = sInf (matrixSpectralValues p c) :=
  by exact @SynchronousBinary.Tsirelson.quadratic_spectral_infima

/- HornConclusion -/

theorem paper_corollary_18_1 :
    ∀ {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i),
    (SameInfima (cycleObjective w) ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → FiniteInfimumGap (cycleObjective w)) :=
  by exact @SynchronousBinary.Tsirelson.corollary_18_1

/- Rational -/

theorem paper_upperEntry_five_card :
    Fintype.card (UpperEntry (Fin 5)) = 15 :=
  by exact @SynchronousBinary.Tsirelson.upperEntry_five_card

theorem paper_rational_five_gap :
    ∀ {m₀ : Moments (Fin 5)} (h₀ : m₀ ∈ normalTracialMomentSet (Fin 5))
    (hn : ¬ MatrixApproximable m₀),
    ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ normalTracialMomentSet (Fin 5) ∧
      IsMaxOn (rationalScore c) (normalTracialMomentSet (Fin 5)) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m :=
  by exact @SynchronousBinary.Tsirelson.rational_five_gap

/- FiveThreshold -/

theorem paper_theorem_5_1 :
    ∀ (S : Five.Source) (hS : Five.Allowed S) (ht : Five.Tests S)
    {n : ℕ} (hn : 1 ≤ n) (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (b : Fin 4 → ℝ) (a c L : ℝ)
    (hp : Five.slope A B D x g d 0 = -a)
    (hc : Five.slope A B D x g d 1 - 2 * Five.slope A B D x g d 0 = c)
    (ha : 0 < a) (hy : Monotone (Five.thresholds n a (b 0) L c)),
    sInf (Five.values S (Five.coeff A B D x g d) b a (Five.thresholds n a (b 0) L c)) =
      sInf (Five.values Five.matrixProducts (Five.coeff A B D x g d) b a
        (Five.thresholds n a (b 0) L c)) :=
  by exact @SynchronousBinary.Tsirelson.theorem_5_1

theorem paper_threshold_comparison :
    ∀ (S : Five.Source) (hS : Five.Allowed S) (ht : Five.Tests S)
    {n : ℕ} (hn : 1 ≤ n) (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (b : Fin 4 → ℝ) (a c L : ℝ)
    (hp : Five.slope A B D x g d 0 = -a)
    (hc : Five.slope A B D x g d 1 - 2 * Five.slope A B D x g d 0 = c)
    (ha : 0 < a) (hy : Monotone (Five.thresholds n a (b 0) L c)),
    ∀ z ∈ Five.values S (Five.coeff A B D x g d) b a (Five.thresholds n a (b 0) L c),
    ∃ w ∈ Five.values Five.matrixProducts (Five.coeff A B D x g d) b a
      (Five.thresholds n a (b 0) L c), w ≤ z :=
  by exact @SynchronousBinary.Tsirelson.threshold_comparison

/- AffineRecovery -/
open SynchronousBinary.Tsirelson.Binary

theorem paper_proposition_7_5 :
    ∀ {k : ℕ} {m : Moments (Fin (k+2))} (r : NormalTracialRealization m)
    (c₀ : ℝ) (c : Fin (k+2) → ℝ) (hu : c (u k) ≠ 0) (hv : c (v k) ≠ 0)
    (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0),
    (splitTable (binaryTable m) ∈ Q _ ↔ binaryTable m ∈ Q _) ∧
    (splitTable (binaryTable m) ∈ Qs _ ↔ binaryTable m ∈ Qs _) ∧
    (splitTable (binaryTable m) ∈ Qa _ ↔ binaryTable m ∈ Qa _) ∧
    ExtensionBound (binaryTable m) c₀ c :=
  by exact @SynchronousBinary.Tsirelson.proposition_7_5

/- SevenApplications -/

theorem paper_corollary_7_2 :
    ∃ g : Rule (Fin 5), Valid g ∧ SynchronousRule g ∧ GameGap g :=
  by exact @SynchronousBinary.Tsirelson.corollary_7_2

theorem paper_corollary_7_6 :
    Q (Fin 4) ⊂ Qs (Fin 4) ∧ Qs (Fin 4) ⊂ Qa (Fin 4) ∧ Qa (Fin 4) ⊂ Qc (Fin 4) ∧
      (∃ p ∈ Qa (Fin 4), p ∉ Qs (Fin 4) ∧ ThreeSynchronous p) ∧
      (∃ p ∈ Qc (Fin 4), p ∉ Qa (Fin 4) ∧ ThreeSynchronous p) :=
  by exact @SynchronousBinary.Tsirelson.corollary_7_6

theorem paper_corollary_7_7 :
    ∃ (p : Table (Fin 4)) (c g : Rule (Fin 4)), p ∈ Qc (Fin 4) ∧
      ThreeSynchronous p ∧ (∀ i j a b, 0 < g i j a b ∧ g i j a b < 1) ∧
      (∀ q, score c q = win g q) ∧ value g (Qa (Fin 4)) < score c p ∧ GameGap g :=
  by exact @SynchronousBinary.Tsirelson.corollary_7_7

end TsirelsonVerification
