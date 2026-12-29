import SynchronousBinary.SynchronousTracialCharacterization
import Mathlib.Analysis.LocallyConvex.Separation

/-! The rational functional in the first assertion of Corollary 1.5.
A nonapproximable tuple is the input. The perturbation argument works on any finite
linearly ordered question set and uses one coefficient per unordered pair, including
the diagonal. We use the same positive rational number for the coefficient tolerance
and the final certified gap. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations

/-- Upper triangular indices including the diagonal. -/
abbrev UpperEntry (ι : Type) [LinearOrder ι] := {ij : ι × ι // ij.1 ≤ ij.2}

theorem upperEntry_five_card : Fintype.card (UpperEntry (Fin 5)) = 15 := by
  decide +kernel

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- A real linear functional with rational coefficients in the upper triangular entries. -/
def rationalScore (c : UpperEntry ι → ℚ) : Moments ι →L[ℝ] ℝ :=
  ∑ e : UpperEntry ι, (c e : ℝ) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) e.val.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) e.val.1)

theorem rationalScore_apply (c : UpperEntry ι → ℚ) (m : Moments ι) :
    rationalScore c m = ∑ e : UpperEntry ι, (c e : ℝ) * m e.val.1 e.val.2 := by
  rw [rationalScore, sum_apply]
  rfl

/-- Linear forms on symmetric moment matrices need only the upper triangle. -/
theorem upperEntry_expansion (f : Moments ι →L[ℝ] ℝ) :
    ∃ a : UpperEntry ι → ℝ, ∀ m : Moments ι, (∀ i j, m i j = m j i) →
      f m = ∑ e : UpperEntry ι, a e * m e.val.1 e.val.2 := by
  let pair (i j : ι) : UpperEntry ι :=
    ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩
  let E (e : UpperEntry ι) : Moments ι := fun i j => if e = pair i j then 1 else 0
  refine ⟨fun e => f (E e), ?_⟩
  intro m hm
  have hM : m = ∑ e : UpperEntry ι, m e.val.1 e.val.2 • E e := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change m i j = m (min i j) (max i j)
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hm i j]
  conv_lhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- If the target is admissible, rounding the separating coefficients upwards
cannot decrease its score and costs at most one tolerance per entry on a competitor. -/
theorem rational_separator {m₀ : Moments ι} (h₀ : Admissible m₀)
    (hn : ¬ MatrixApproximable m₀) :
    ∃ (c : UpperEntry ι → ℚ) (δ : ℚ), 0 < δ ∧
      ∀ m : Moments ι, MatrixApproximable m →
        rationalScore c m + (δ : ℝ) < rationalScore c m₀ := by
  obtain ⟨f,r,hsep,hr⟩ := geometric_hahn_banach_closed_point
    (matrixApproximable_convex (ι := ι)) matrixApproximable_isClosed hn
  obtain ⟨a,ha⟩ := upperEntry_expansion f
  let N : ℝ := Fintype.card (UpperEntry ι)
  have hN : 0 < N + 1 := by unfold N; positivity
  obtain ⟨δ,hδ,hgap⟩ := exists_rat_btwn (div_pos (sub_pos.mpr hr) hN)
  have gap := (lt_div_iff₀ hN).mp hgap
  choose c hc using fun e => exists_rat_btwn (lt_add_of_pos_right (a e) hδ)
  have hb : f m₀ ≤ rationalScore c m₀ := by
    rw [ha m₀ h₀.1, rationalScore_apply]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (hc e).1.le (h₀.2.1 _ _)
  refine ⟨c,δ,by exact_mod_cast hδ,?_⟩
  intro m hm
  have hm' := matrixApproximable_admissible _ hm
  have hh : rationalScore c m ≤ f m + N * (δ : ℝ) := by
    rw [rationalScore_apply, ha m hm'.1]
    calc
      _ ≤ ∑ e : UpperEntry ι, (a e * m e.val.1 e.val.2 + (δ : ℝ)) := by
        apply Finset.sum_le_sum
        intro e _
        have he : m e.val.1 e.val.2 ≤ 1 := by
          linarith [hm'.2.2.1 e.val.1 e.val.2, hm'.2.2.2 e.val.1 e.val.1]
        have h1 := mul_le_mul_of_nonneg_right (hc e).2.le (hm'.2.1 e.val.1 e.val.2)
        have h2 := mul_le_mul_of_nonneg_left he hδ.le
        linarith
      _ = _ := by simp [Finset.sum_add_distrib, N]
  linarith [hsep m hm]

/-- The bound applies to the supremum over actual single full matrix algebras.
The tracial maximizer is attained in a faithful normal finite von Neumann model. -/
theorem rational_tracial_gap {m₀ : Moments ι} (h₀ : m₀ ∈ normalTracialMomentSet ι)
    (hn : ¬ MatrixApproximable m₀) :
    ∃ (c : UpperEntry ι → ℚ) (δ : ℚ) (m : Moments ι), 0 < δ ∧
      m ∈ normalTracialMomentSet ι ∧ IsMaxOn (rationalScore c) (normalTracialMomentSet ι) m ∧
      sSup (rationalScore c '' {a : Moments ι | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m := by
  have hm₀ : Admissible m₀ := admissible_tableMoments _ (normal_moments_commuting_table h₀).2
  obtain ⟨c,δ,hδ,hsep⟩ := rational_separator hm₀ hn
  obtain ⟨m,hm,hmax⟩ := normal_tracial_moments_compact_convex.1.exists_isMaxOn
    ⟨m₀,h₀⟩ (rationalScore c).continuous.continuousOn
  refine ⟨c,δ,m,hδ,hm,hmax,?_⟩
  have hne : {a : Moments ι | MatrixRealizable a}.Nonempty := by
    let P : ι → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 0
    exact ⟨matrixMoments P, 1, by decide, P, fun _ => by simp [P, IsMatrixProjection], rfl⟩
  apply le_sub_iff_add_le.mp
  apply csSup_le (hne.image _)
  rintro _ ⟨a,ha,rfl⟩
  exact le_sub_iff_add_le.mpr
    ((hsep a (matrixRealizable_approximable a ha)).le.trans (hmax h₀))

/-- Corollary 1.5, first assertion, given a witness to failure of E₅. -/
theorem rational_five_gap {m₀ : Moments (Fin 5)} (h₀ : m₀ ∈ normalTracialMomentSet (Fin 5))
    (hn : ¬ MatrixApproximable m₀) :
    ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ normalTracialMomentSet (Fin 5) ∧
      IsMaxOn (rationalScore c) (normalTracialMomentSet (Fin 5)) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m :=
  rational_tracial_gap h₀ hn

/-- The rational gap also holds against all synchronous limits of tensor strategies,
even if the strategies in the approximating family are not synchronous. -/
theorem rational_table_gap {p : Table ι} (hp : CommutingRealizable p)
    (hs : ∀ i a b, a ≠ b → p i i a b = 0)
    (hn : p ∉ closure {q : Table ι | FiniteTensorRealizable q}) :
    ∃ (c : UpperEntry ι → ℚ) (δ : ℚ), 0 < δ ∧
      ∀ q : Table ι, q ∈ closure {t : Table ι | FiniteTensorRealizable t} →
        (∀ i a b, a ≠ b → q i i a b = 0) →
        rationalScore c (tableMoments q) + (δ : ℝ) < rationalScore c (tableMoments p) := by
  have ht := (physical_synchrony_iff p (Or.inr (Or.inr hp))).mpr hs
  have hno : ¬ MatrixApproximable (tableMoments p) := by
    intro hm
    apply hn
    rw [← binaryTable_reconstruct p ht]
    exact matrixApproximable_mem_quantum_closure hm
  obtain ⟨c,δ,hδ,hsep⟩ := rational_separator (admissible_tableMoments p ht) hno
  exact ⟨c,δ,hδ,fun q hq hsq => hsep _ (quantum_closure_matrixApproximable hq hsq)⟩

end SynchronousBinary.Tsirelson
