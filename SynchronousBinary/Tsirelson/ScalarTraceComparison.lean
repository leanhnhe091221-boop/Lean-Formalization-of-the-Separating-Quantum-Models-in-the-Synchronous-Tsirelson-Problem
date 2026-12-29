import SynchronousBinary.Tsirelson.ScalarTracePolar
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Data.Matrix.Basis

/-! ## Comparing the initial projection to one coordinate of the amplification
The strict comparison proof uses the partial-isometry order, as in
`VonNeumannFactor.equal_trace_projection_equivalence`. Only positivity is
needed here, since the two traces are strictly ordered. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor HilbertMatrix MatrixSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compare_strict (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P Q : M.toStarSubalgebra) (p : IsStarProjection P) (q : IsStarProjection Q)
    (lt : (τ Q).re < (τ P).re) :
    ∃ T : M.toStarSubalgebra, star T * T = Q ∧ P * T = T ∧ T * Q = T := by
  let S : Set (PartialIsometry M) := {T | T.initial ≤ Q ∧ T.final ≤ P}
  let Z := PartialIsometry.zero M
  have hz : Z ∈ S := by
    constructor
    · simpa only [Z, PartialIsometry.zero, PartialIsometry.initial, star_zero, zero_mul] using q.nonneg
    · simpa only [Z, PartialIsometry.zero, PartialIsometry.final, star_zero, zero_mul] using p.nonneg
  obtain ⟨T, ht, maximal⟩ := zorn_le₀ S (by
    intro c hc chain
    rcases c.eq_empty_or_nonempty with he | hne
    · exact ⟨Z, hz, by simp [he]⟩
    · let : Nonempty c := hne.to_subtype
      let : IsDirectedOrder c := chain.directedOn.isDirectedOrder
      obtain ⟨W, _, hw, wi, wf⟩ := PartialIsometry.monotone_strong_limit
        (fun V : c => V.val) (fun _ _ h => h)
      exact ⟨W, ⟨wi ⟨Q,q⟩ (fun v => (hc v.property).1), wf ⟨P,p⟩ (fun v => (hc v.property).2)⟩,
        fun v hv => hw ⟨v,hv⟩⟩)
  have hi : T.initial ≤ Q := ht.1
  have hf : T.final ≤ P := ht.2
  have hP := (T.final_projection.le_iff_sub p).mp hf
  have hQ := (T.initial_projection.le_iff_sub q).mp hi
  have big : P - T.final ≠ 0 := by
    intro h
    have he : τ P = τ T.initial := by rw [sub_eq_zero.mp h]; exact cyc _ _
    exact lt.not_ge (he.symm ▸ (Complex.le_def.mp (τ.monotone hi)).1)
  have eq : T.initial = Q := by
    by_contra ne
    obtain ⟨U, hu, _, _, ui, uf, tr⟩ := nonzero_corner_partial_isometry M factor
      (P - T.final) (Q - T.initial) hP hQ big (sub_ne_zero.mpr (Ne.symm ne))
    let V : PartialIsometry M := ⟨U, tr⟩
    obtain ⟨W, wi, wf, le, diff⟩ := PartialIsometry.corner_extension P Q p q T V hi hf ui uf hu
    exact diff (le_antisymm (maximal ⟨wi,wf⟩ le) le)
  refine ⟨T.val, eq, ?_, by rw [← eq, T.mul_initial]⟩
  have he := (T.final_projection.le_iff_mul_eq_right p).mp hf
  calc
    _ = P * (T.final * T.val) := by rw [T.final_mul]
    _ = _ := by rw [← mul_assoc, he, T.final_mul]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem amplification_factor (M : VonNeumannAlgebra H) (factor : IsFactor M) :
    IsFactor (amplification (I := J) M) := by
  intro z h
  let Φ := amplificationEquiv (I := J) M
  have hz : Φ.symm z ∈ Set.center (Matrix J J M.toStarSubalgebra) := by
    rw [Semigroup.mem_center_iff]
    intro a
    simpa only [map_mul, Φ.symm_apply_apply] using congrArg Φ.symm (h (Φ a)).symm.eq
  rw [Matrix.center_eq_scalar_image] at hz
  obtain ⟨x, hx, eq⟩ := hz
  obtain ⟨b, hb⟩ := factor x (fun a => (Semigroup.mem_center_iff.mp hx a).symm)
  refine ⟨b, Φ.symm.injective ?_⟩
  change Φ.symm z = Φ.symm (b • 1)
  rw [map_smul Φ.symm, map_one Φ.symm, ← eq, hb]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

theorem compare_in_amplification (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : Matrix J J M.toStarSubalgebra) (p : IsStarProjection P)
    (lt : (∑ i, τ (P i i)).re < 1) (j : J) :
    ∃ T : Matrix J J M.toStarSubalgebra, star T * T = P ∧ Matrix.single j j 1 * T = T ∧
      T * P = T := by
  let Φ := amplificationEquiv (I := J) M
  let ρ := representedTrace Φ τ
  let E : Matrix J J M.toStarSubalgebra := Matrix.single j j 1
  have e : IsStarProjection E := by
    constructor
    · change E * E = E
      simp [E, Matrix.single_mul_single_same]
    · change E.conjTranspose = E
      simp [E]
  have he : ρ (Φ E) = 1 := by
    unfold ρ
    rw [representedTrace_map]
    simp [E, Matrix.single, apply_ite, one]
  have hp : (ρ (Φ P)).re < (ρ (Φ E)).re := by
    rw [he]
    exact (congrArg Complex.re (representedTrace_map Φ τ P)).trans_lt lt
  obtain ⟨v, vi, vf, vt⟩ := compare_strict _ (amplification_factor M factor) ρ
    (representedTrace_properties Φ τ one cyc).2 (Φ E) (Φ P) (e.map Φ) (p.map Φ) hp
  refine ⟨Φ.symm v, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_star, Φ.symm_apply_apply] using congrArg Φ.symm vi
  · simpa only [map_mul, Φ.symm_apply_apply] using congrArg Φ.symm vf
  · simpa only [map_mul, Φ.symm_apply_apply] using congrArg Φ.symm vt


/-- Read a column from the single nonzero row of the comparison partial
isometry. Its Gram sum is the initial projection. -/
theorem column_of_row {A : Type*} [Ring A] [StarRing A]
    (P T : Matrix J J A) (j : J)
    (t : star T * T = P) (row : Matrix.single j j 1 * T = T)
    (tp : T * P = T) :
    ∃ V : J → A, blocks V = P ∧ IsStarProjection (∑ i, Y V i) := by
  let V := fun i => star (T j i)
  have block : ∀ i k, V i * star (V k) = P i k := by
    intro i k
    have he := congrArg (fun L : Matrix J J A => L i k) t
    change (T.conjTranspose * T) i k = P i k at he
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at he
    · simpa only [V, Matrix.conjTranspose_apply, star_star] using he
    · intro a _ ha
      have hz : T a k = 0 := by
        calc
          _ = (Matrix.single j j 1 * T : Matrix J J A) a k := by rw [row]
          _ = _ := Matrix.single_mul_apply_of_ne _ _ _ _ _ ha _
      rw [hz, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  let B := ∑ i, Y V i
  have b : ∀ k, B * star (V k) = star (V k) := by
    intro k
    calc
      _ = ∑ i, star (V i) * (V i * star (V k)) := by
        simp only [B, Y, Finset.sum_mul, mul_assoc]
      _ = (T * P) j k := by
        simp_rw [block]
        simp only [V, star_star, Matrix.mul_apply]
      _ = _ := by rw [tp]; simp [V]
  refine ⟨V, Matrix.ext block, ?_, ?_⟩
  · change B * (∑ i, Y V i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Y, ← mul_assoc, b]
  · change star (∑ i, Y V i) = _
    simp only [star_sum, Y, star_mul, star_star]

/-- The scalar partial trace constraint supplies exactly the column needed
in the word estimate, with no comparison witness assumed. -/
theorem column_of_projection (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : Matrix J J M.toStarSubalgebra) (p : IsStarProjection P)
    (κ : ℝ) (hk : κ < 1) (partialTrace : (∑ j, P j j) = κ • (1 : M.toStarSubalgebra)) (j : J) :
    ∃ V : J → M.toStarSubalgebra, blocks V = P ∧ IsStarProjection (∑ i, Y V i) ∧
      (∑ i, X V i) = κ • (1 : M.toStarSubalgebra) := by
  have lt : (∑ i, τ (P i i)).re < 1 := by
    let ρ := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
    have unit : ρ 1 = 1 := by change (τ 1).re = 1; rw [one, Complex.one_re]
    rw [← map_sum, partialTrace]
    change ρ (κ • (1 : M.toStarSubalgebra)) < 1
    rw [map_smul, unit, smul_eq_mul, mul_one]
    exact hk
  obtain ⟨T, hT, row, tp⟩ := compare_in_amplification M factor τ one cyc P p lt j
  obtain ⟨V, hV, proj⟩ := column_of_row P T j hT row tp
  refine ⟨V, hV, proj, ?_⟩
  change (∑ i, blocks V i i) = _
  rw [hV, partialTrace]

/-- Lemma 8.1, cost inequality and commutator for arbitrary block
projections in a finite factor. The zero-cost label is `none`. -/
theorem projection_bound {I : Type*} [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (D η r : ℝ) (hD : 0 < D)
    [Fintype (Lower c D)] (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (P : Matrix (Option I) (Option I) M.toStarSubalgebra) (p : IsStarProjection P)
    (partialTrace : (∑ j, P j j) = (1-r) • (1 : M.toStarSubalgebra)) :
    let target := r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)
    target ≤ (∑ i, c i * (τ (P (some i) (some i))).re) ∧
    ((∑ i, c i * (τ (P (some i) (some i))).re) = target →
      ∃ L : M.toStarSubalgebra, IsSelfAdjoint L ∧
      Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : M.toStarSubalgebra) + L)) P) := by
  obtain ⟨V, hV, proj, sx⟩ := column_of_projection M factor τ one cyc P p (1-r) (by linarith)
    partialTrace none
  rw [← hV]
  exact factor_column_bound M factor τ one cyc faith V _ proj c hc D η r hD hr rp sx rfl

end SynchronousBinary.Tsirelson.ScalarTrace
