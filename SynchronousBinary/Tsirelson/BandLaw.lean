import SynchronousBinary.Tsirelson.BandGrid

/-! Proposition 15.2, from the unconstrained form of (15.3).
Compactness and convexity of the full matrix-limit law and cost pairs
are proved here, including simultaneous realization in one ultraproduct. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Six Filter Topology MeasureTheory
open scoped ComplexOrder CStarAlgebra

abbrev GridLabel := Fin 4 ⊕ (ℕ × ℕ)

def relabel : GridLabel → Label :=
  Sum.map id fun p => node p.1 p.2

theorem realize_enlarged {m : Data} (hm : m ∈ enlarged) :
    ∃ z ∈ matrixLimits, central m = z.1 ∧ ∀ y, value y m = calls (law z) y := by
  have hh := matrixHull_reindex (enlarged_subset hm) relabel
  obtain ⟨d,hd,Q,hq,hv⟩ := matrixHull_countable_realization hh
  let U := hyperfilter ℕ
  let z : System := ⟨central m,
    { Hilbert := MatrixTraceHilbert d hd U
      algebra := matrixVonNeumannAlgebra d hd U
      trace := matrixFinitePositiveTrace d hd U
      normalized := matrixFiniteTrace_one d hd U
      cyclic := matrixFiniteTrace_mul_comm d hd U
      faithful := fun a => (matrixFiniteTrace_faithful d hd U a).mp
      normal := matrixFiniteTrace_normal_positive d hd U
      finite := matrixFinite_isometry_unitary d hd U
      projections := fun i => Q (.inl i)
      isProjection := fun i => hq (.inl i)
      moments := fun i j => (hv (.inl i) (.inl j)).symm }⟩
  have hz : z ∈ matrixLimits := ⟨d,hd,matrixFiniteEquiv d hd U Nat.hyperfilter_le_atTop,
    matrixFiniteEquiv_trace d hd U Nat.hyperfilter_le_atTop⟩
  refine ⟨z,hz,rfl,simultaneous_maximum hm z rfl ?_⟩
  intro n j
  let i : GridLabel := .inr (n,j)
  let R : z.2.algebra.toStarSubalgebra := Q i
  have hR : IsStarProjection R := hq i
  rw [value_eq m z _ R hR (fun k => (hv i (.inl k)).symm) (hv i i).symm,
    calls,law_hinge]
  exact TracialPositivePart.projection_pairing_le_posPart z.2.trace z.2.cyclic _ _ hR
    ((sum_nonneg z).isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))

def readout (C : Moments (Fin 4)) (b : Fin 4 → ℝ) :
    Data →L[ℝ] ((Interval → ℝ) × ℝ) :=
  (ContinuousLinearMap.pi value).prod (objective C b)

theorem graph_image (C : Moments (Fin 4)) (b : Fin 4 → ℝ) :
    graph law (cost C b) matrixLimits = readout C b '' enlarged := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨m,hm,he,hv⟩ := mark_system z hz
    exact ⟨m,subset_closure (subset_convexHull ℝ _ hm),Prod.ext
      (funext hv) (objective_eq C b m z he)⟩
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨z,hz,he,hv⟩ := realize_enlarged hm
    exact ⟨z,hz,(Prod.ext (funext hv) (objective_eq C b m z he)).symm⟩

theorem graph_compact_convex (C : Moments (Fin 4)) (b : Fin 4 → ℝ) :
    IsCompact (graph law (cost C b) matrixLimits) ∧ Convex ℝ (graph law (cost C b) matrixLimits) := by
  rw [graph_image]
  exact ⟨enlarged_compact.image (readout C b).continuous,
    (convex_convexHull ℝ marked).closure.linear_image (readout C b).toLinearMap⟩

/-- No assumptions on compactness, choice of cuts, measures, or scores are
needed beyond the projection interaction inequality with unrestricted U. -/
theorem four_of_interaction (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (t : System)
    (h : InteractionTransfer C b t) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost C b w ≤ cost C b t :=
  prescribe_four C b t h (graph_compact_convex C b).1 (graph_compact_convex C b).2


/-- Lemma 15.1 as used for Proposition 15.2. The linear coefficients on
the filler projections have been set to zero. -/
def ScalarTransfer (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (t : System) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (γ L η : ℝ), 0 < γ → γ < 1 → 20 < L →
  ∀ (f : Fin n → ℝ) (U : Fin n → t.2.algebra.toStarSubalgebra)
    (V : Fin m → t.2.algebra.toStarSubalgebra),
    (∀ i, IsStarProjection (U i)) → (∀ i, IsStarProjection (V i)) →
    sumOp t + ∑ i, U i + ∑ i, V i = η • (1:t.2.algebra.toStarSubalgebra) →
    ∃ w ∈ matrixLimits, ∃ (U' : Fin n → w.2.algebra.toStarSubalgebra)
        (V' : Fin m → w.2.algebra.toStarSubalgebra),
      (∀ i, IsStarProjection (U' i)) ∧ (∀ i, IsStarProjection (V' i)) ∧
      sumOp w + ∑ i, U' i + ∑ i, V' i = η • (1:w.2.algebra.toStarSubalgebra) ∧
      interaction C b γ L f w U' ≤ interaction C b γ L f t U

/-- Here the number of fillers is unrestricted. One complement for each
central or cut projection suffices, with no need to extend the algebra. -/
theorem remove_scalar_constraint {C : Moments (Fin 4)} {b : Fin 4 → ℝ} {t : System}
    (h : ScalarTransfer C b t) : InteractionTransfer C b t := by
  intro n hn γ L hγ hγ' hL f U hU
  let W : Fin (4+n) → t.2.algebra.toStarSubalgebra := Fin.append t.2.projections U
  have hp (i : Fin (4+n)) : IsStarProjection (W i) := by
    refine Fin.addCases ?_ ?_ i
    · intro k
      simpa only [W,Fin.append_left] using t.2.isProjection k
    · intro k
      simpa only [W,Fin.append_right] using hU k
  let V := fun i => 1 - W i
  have hs : (∑ i, W i) = sumOp t + ∑ i, U i := by
    simp only [W,sumOp,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have hv : sumOp t + ∑ i, U i + ∑ i, V i =
      ((4+n : ℕ) : ℝ) • (1:t.2.algebra.toStarSubalgebra) := by
    rw [← hs]
    simp only [V,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
    abel
  obtain ⟨w,hw,U',_,hu',_,_,he⟩ := h n (4+n) hn (by omega) γ L _ hγ hγ' hL f U V
    hU (fun i => (hp i).one_sub) hv
  exact ⟨w,hw,U',hu',he⟩

/-- The implication from the scalar interaction of Lemma 15.1 to
Proposition 15.2, for any real four-by-four coefficient matrix. -/
theorem proposition_15_2_of_scalar_transfer (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (t : System)
    (h : ScalarTransfer C b t) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost C b w ≤ cost C b t :=
  four_of_interaction C b t (remove_scalar_constraint h)

end SynchronousBinary.Tsirelson.Band
