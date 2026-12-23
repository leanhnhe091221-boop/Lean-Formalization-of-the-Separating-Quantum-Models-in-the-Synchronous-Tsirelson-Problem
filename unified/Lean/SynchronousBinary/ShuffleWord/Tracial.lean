import SynchronousBinary.ShuffleWord.Gap

/-! # Spectral obstruction and BMV tests in a tracial von Neumann algebra

Theorem 3.3 and the first assertion of Theorem 3.4 hold at this level.
The transfer lemmas at the end apply to any trace-preserving unital star homomorphism.
-/

noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder

/-- The hypotheses on a triple in Theorem 3.3. The spectral laws are encoded
by all real pencil moments in one and the same matrix tracial ultraproduct. -/
def IsPencilWitness (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra) : Prop :=
  0 ≤ a ∧ ‖a‖ ≤ 1 ∧ 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ a * b = 0 ∧
  (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
  ¬ MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) a b c

/-- Theorem 3.3. The original obstruction hides its number of labels.
Any common positive upper bound on both norms works in place of 4h. -/
theorem exists_obstructed_contractive_pencil :
    ∃ (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra), IsPencilWitness M a b c := by
  obtain ⟨M, a, b, c, pa, pb, ab, fa, fb, pc, bad⟩ := exists_obstructed_pencil
  let t : ℝ := max 1 (max ‖a‖ ‖b‖)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (x : M.algebra.toStarSubalgebra) (hx : ‖x‖ ≤ t) : ‖t⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (inv_mul_le_one₀ ht).mpr hx
  have fin (x : M.algebra.toStarSubalgebra) (hx : (spectrum ℝ x).Finite) :
      (spectrum ℝ (t⁻¹ • x)).Finite := by
    let r := Units.mk0 t⁻¹ (inv_ne_zero ht.ne')
    change (spectrum ℝ (r • x)).Finite
    rw [spectrum.unit_smul_eq_smul]
    exact hx.image (r • ·)
  refine ⟨M, t⁻¹ • a, t⁻¹ • b, c, smul_nonneg (inv_nonneg.mpr ht.le) pa,
    bound a ((le_max_left _ _).trans (le_max_right _ _)),
    smul_nonneg (inv_nonneg.mpr ht.le) pb, bound b ((le_max_right _ _).trans (le_max_right _ _)),
    ?_, fin a fa, fin b fb, pc, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, ab, smul_zero, smul_zero]
  · rintro ⟨d, hd, U, hU, X, Y, Z, hX, hY, hZ, laws⟩
    apply bad
    refine ⟨d, hd, U, hU, t • X, t • Y, Z, (IsSelfAdjoint.all t).smul hX,
      (IsSelfAdjoint.all t).smul hY, hZ, fun u v s k => ?_⟩
    have eq := laws (u*t) (v*t) s k
    rw [smul_smul, smul_smul, mul_inv_cancel_right₀ ht.ne', mul_inv_cancel_right₀ ht.ne'] at eq
    rw [smul_smul, smul_smul]
    exact eq

/-- The maximum-error formulation, with the tests and tolerance chosen
before the dimension and the selfadjoint matrices. -/
def HasBMVGap (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra) : Prop :=
  ∃ (F : Finset Shuffle.Index) (hne : F.Nonempty), (∀ α ∈ F, 0 < α.card) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d →
      ∀ Y : Fin 3 → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsSelfAdjoint (Y i)) →
        ε ≤ F.sup' hne (fun α =>
          ‖M.trace (Shuffle.bmv ![a,b,c] α) - (Shuffle.bmv Y α).trace / (d : ℂ)‖)

/-- For a fixed nonempty finite family, the maximum is at least ε precisely
when one of the tests has error at least ε. -/
theorem hasBMVGap_iff {M : FiniteModel} {a b c : M.algebra.toStarSubalgebra} :
    HasBMVGap M a b c ↔ Shuffle.Gap M.trace ![a,b,c] := by
  constructor
  · rintro ⟨F, ne, pos, ε, hε, gap⟩
    refine ⟨F, ne, pos, ε, hε, fun d hd Y hY => ?_⟩
    exact (Finset.le_sup'_iff ne).mp (gap d hd Y hY)
  · rintro ⟨F, ne, pos, ε, hε, gap⟩
    refine ⟨F, ne, pos, ε, hε, fun d hd Y hY => ?_⟩
    exact (Finset.le_sup'_iff ne).mpr (gap d hd Y hY)

/-- Theorem 3.4, first assertion, for every triple as in Theorem 3.3. -/
theorem IsPencilWitness.bmv_gap {M : FiniteModel} {a b c : M.algebra.toStarSubalgebra}
    (h : IsPencilWitness M a b c) : HasBMVGap M a b c := by
  obtain ⟨_, na, _, nb, _, _, _, pc, bad⟩ := h
  exact hasBMVGap_iff.mpr
    (Shuffle.gap_of_obstructed_pencil M a b c na nb (IsStarProjection.norm_le _ pc) bad)

/-- A trace-preserving map preserves the trace of each BMV polynomial. -/
theorem trace_bmv_map {M N : FiniteModel}
    (φ : M.algebra.toStarSubalgebra →⋆ₐ[ℂ] N.algebra.toStarSubalgebra)
    (pres : ∀ x, N.trace (φ x) = M.trace x)
    (X : Fin 3 → M.algebra.toStarSubalgebra) (α : Shuffle.Index) :
    N.trace (Shuffle.bmv (φ ∘ X) α) = M.trace (Shuffle.bmv X α) := by
  rw [← pres]
  congr 1
  simp only [Shuffle.bmv, map_sum, map_list_prod, List.map_map]

/-- In particular the same F and ε work after applying φ. -/
theorem bmv_max_error_map {M N : FiniteModel}
    (φ : M.algebra.toStarSubalgebra →⋆ₐ[ℂ] N.algebra.toStarSubalgebra)
    (pres : ∀ x, N.trace (φ x) = M.trace x)
    (X : Fin 3 → M.algebra.toStarSubalgebra) (F : Finset Shuffle.Index) (hne : F.Nonempty)
    {d : ℕ} (Y : Fin 3 → Matrix (Fin d) (Fin d) ℂ) :
    F.sup' hne (fun α =>
      ‖N.trace (Shuffle.bmv (φ ∘ X) α) - (Shuffle.bmv Y α).trace / (d : ℂ)‖) =
    F.sup' hne (fun α =>
      ‖M.trace (Shuffle.bmv X α) - (Shuffle.bmv Y α).trace / (d : ℂ)‖) := by
  simp only [trace_bmv_map φ pres]

end SynchronousBinary.Six
