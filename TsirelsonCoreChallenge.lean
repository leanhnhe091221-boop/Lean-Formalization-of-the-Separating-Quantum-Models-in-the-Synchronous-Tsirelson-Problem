import TsirelsonCore

/- Comparator reference statements only. No solution module is imported. -/
open SynchronousBinary SynchronousBinary.Tsirelson SynchronousBinary.QuantumCorrelations
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace TsirelsonCore

theorem exact_four :
    Exact 4 := by
  sorry

theorem equality_le_four :
    ∀ {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4),
    Cq n = Cqa n ∧ Cqa n = Cqc n := by
  sorry

theorem closed_iff_le_four :
    ∀ (n : ℕ) (hn : 1 ≤ n),
    Cq n = Cqa n ↔ n ≤ 4 := by
  sorry

theorem nonclosure_ge_five :
    ∀ {n : ℕ} (h : 5 ≤ n),
    Cq n ⊂ Cqa n := by
  sorry

theorem separation_ge_six :
    ∀ {n : ℕ} (hn : 6 ≤ n),
    Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n := by
  sorry

theorem dichotomy_iff_not_E_five :
    Dichotomy ↔ ¬ E 5 := by
  sorry

theorem ConnesEmbeddable_approximate :
    ∀ {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 0 < k) (P : ι → Matrix (Fin k) (Fin k) A)
    (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0 < ε),
    ∃ r : ℕ, 0 < r ∧ ∃ Q : ι → Matrix (Fin r) (Fin r) ℂ, (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (r : ℂ)‖ < ε := by
  sorry

theorem theorem_1_3 :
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
      IsLeast {d : ℕ | 0 < d ∧ m ∈ fixedSizeMoments (Fin 4) d} 2) := by
  sorry

theorem proposition_2_1 :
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
    closure (finiteNormalTracialMomentSet ι)=closure {m : Moments ι | MatrixRealizable m} := by
  sorry

theorem E_iff_eq :
    ∀ (n : ℕ),
    E n ↔ Cqa n = Cqc n := by
  sorry

theorem E_iff_density :
    ∀ (n : ℕ),
    E n ↔ closure (Dfin n) = D n := by
  sorry

theorem lemma_3_1 :
    closure (Dfin 4) = D 4 := by
  sorry

theorem corollary_1_5_cycle :
    FiniteInfimumGap (fun _ : Fin 5 => 1) := by
  sorry

theorem corollary_6_2 :
    SameInfima (fun _ : Fin 5 => 1) → ∀ n : ℕ, 1 ≤ n → E n := by
  sorry

theorem odd_weighted_gap :
    ∀ {n : ℕ} [NeZero n], 5 ≤ n → Odd n →
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → FiniteInfimumGap w := by
  sorry

theorem corollary_18_1_ge_four :
    ∀ {n : ℕ} [NeZero n], 4 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      (SameInfima w ↔ Even n) ∧ (Odd n → FiniteInfimumGap w) := by
  sorry

theorem lemma_17_1_vonNeumann :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
      VonNeumannProjection.NormalOnPositive M τ → SeparablePredual M.toStarSubalgebra →
      (∀ (n : ℕ) (P : Fin n → Matrix (Fin 3) (Fin 3) M.toStarSubalgebra),
        (∀ i, IsStarProjection (P i)) →
        MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)) →
      ConnesEmbeddable τ := by
  sorry

theorem spectral_test :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) := by
  sorry

theorem quadratic_spectral_infima :
    ∀ (p : Polynomial ℚ), p.natDegree ≤ 2 → ∀ (c : UpperEntry (Fin 4) → ℚ),
      sInf (tracialSpectralValues p c) = sInf (matrixSpectralValues p c) := by
  sorry

theorem not_E_five :
    ¬ E 5 := by
  sorry

theorem theorem_1_1 :
    Dichotomy := by
  sorry

theorem theorem_1_2 :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x)=0 → x=0) →
      VonNeumannProjection.NormalOnPositive N τ → SeparablePredual N.toStarSubalgebra →
      (ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5) := by
  sorry

theorem theorem_1_4 :
    (E 5 → SameInfima (fun _ : Fin 5 => 1)) ∧
    (SameInfima (fun _ : Fin 5 => 1) → ∀ n : ℕ, 1 ≤ n → E n) := by
  sorry

theorem corollary_1_5 :
    RationalSeparation ∧ FiniteInfimumGap (fun _ : Fin 5 => 1) := by
  sorry

theorem corollary_18_1 :
    ∀ {n : ℕ} [NeZero n], 3 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      (SameInfima w ↔ n = 3 ∨ Even n) ∧
      (n ≠ 3 → Odd n → FiniteInfimumGap w) := by
  sorry

/- December 29 manuscript. Both source classes in Theorem 5.1 use the
same positive affine test. The game values range over the full models. -/
open SynchronousBinary.Tsirelson.Binary

theorem theorem_5_1 :
    ∀ (S : Five.Source), Five.Allowed S → Five.Tests S →
    ∀ {n : ℕ}, 1 ≤ n → ∀ (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ),
      (∀ i, 0 < x i) → 0 < g → 0 < d →
    ∀ (b : Fin 4 → ℝ) (a c L : ℝ), Five.slope A B D x g d 0 = -a →
      Five.slope A B D x g d 1 - 2 * Five.slope A B D x g d 0 = c →
      0 < a → Monotone (Five.thresholds n a (b 0) L c) →
    sInf (Five.values S (Five.coeff A B D x g d) b a (Five.thresholds n a (b 0) L c)) =
      sInf (Five.values Five.matrixProducts (Five.coeff A B D x g d) b a
        (Five.thresholds n a (b 0) L c)) := by
  sorry

theorem corollary_7_2 :
    ∃ g : Rule (Fin 5), Valid g ∧ SynchronousRule g ∧ GameGap g := by
  sorry

theorem proposition_7_5 :
    ∀ {k : ℕ} {m : Moments (Fin (k+2))} (r : NormalTracialRealization m)
      (c₀ : ℝ) (c : Fin (k+2) → ℝ), c (u k) ≠ 0 → c (v k) ≠ 0 →
      c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0 →
    (splitTable (binaryTable m) ∈ Q (Fin (k+1)) ↔ binaryTable m ∈ Q (Fin (k+2))) ∧
    (splitTable (binaryTable m) ∈ Qs (Fin (k+1)) ↔ binaryTable m ∈ Qs (Fin (k+2))) ∧
    (splitTable (binaryTable m) ∈ Qa (Fin (k+1)) ↔ binaryTable m ∈ Qa (Fin (k+2))) ∧
    ExtensionBound (binaryTable m) c₀ c := by
  sorry

theorem corollary_7_6 :
    Q (Fin 4) ⊂ Qs (Fin 4) ∧ Qs (Fin 4) ⊂ Qa (Fin 4) ∧ Qa (Fin 4) ⊂ Qc (Fin 4) ∧
      (∃ p ∈ Qa (Fin 4), p ∉ Qs (Fin 4) ∧ ThreeSynchronous p) ∧
      (∃ p ∈ Qc (Fin 4), p ∉ Qa (Fin 4) ∧ ThreeSynchronous p) := by
  sorry

theorem corollary_7_7 :
    ∃ (p : Table (Fin 4)) (c g : Rule (Fin 4)), p ∈ Qc (Fin 4) ∧
      ThreeSynchronous p ∧ (∀ i j a b, 0 < g i j a b ∧ g i j a b < 1) ∧
      (∀ q, score c q = win g q) ∧ value g (Qa (Fin 4)) < score c p ∧ GameGap g := by
  sorry

end TsirelsonCore
