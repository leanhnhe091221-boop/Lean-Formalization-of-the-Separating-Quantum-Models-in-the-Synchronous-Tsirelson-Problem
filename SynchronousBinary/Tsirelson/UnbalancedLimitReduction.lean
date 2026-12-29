import SynchronousBinary.Tsirelson.UnbalancedLimitSelection
import SynchronousBinary.FourObjectiveVariation
import SynchronousBinary.ProjectionCornerMatrices
import SynchronousBinary.RectangularNormalizedTrace

/-! Reduction of local optimization to irreducible stationary matrices.
Choosing the smallest dimension attaining the score threshold avoids a
choice of simultaneous block diagonalization. -/

noncomputable section
namespace SynchronousBinary.Tsirelson
open Matrix MatrixAnalysis FourGraded
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

def IrreducibleFour (P : Fin 4 → CMatrix d) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ), (∀ i, ∀ x ∈ W, (P i).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤

def StationaryFour (a : Fin 6 → ℝ) (P : Fin 4 → CMatrix d) : Prop :=
  ∀ i, Commute (P i) (∑ j, sixWeights a i j • P j)

/-- A maximizer in a fixed dimension is stationary there. -/
theorem stationaryFour_of_maximum (hd : 0 < d)
    (P : Fin 4 → CMatrix d) (hP : ∀ i, IsMatrixProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ)
    (hm : IsMaxOn (fourObjective b a) (fixedSizeMoments (Fin 4) d) (matrixMoments P)) :
    StationaryFour a P := by
  let : NeZero d := ⟨hd.ne'⟩
  let τ : CMatrix d →L[ℝ] ℝ := matrixTraceRealCLM d
  have htr (X Y : CMatrix d) : τ (X * Y) = τ (Y * X) := matrixTraceReal_mul_comm d X Y
  have hfaith (X : CMatrix d) (h : τ (star X * X) = 0) : X = 0 := by
    apply (hsNorm_eq_zero_iff X).mp
    rw [hsNorm_eq_sqrt_trace, normalizedTrace_re]
    change (Xᴴ * X).trace.re / (d : ℝ) = 0 at h
    rw [h, Real.sqrt_zero]
  have hp (i) : IsStarProjection (P i) := isStarProjection_iff'.mpr (hP i)
  have hlocal := objective_maximum_local τ htr P hp b a
    (fun Q hQ => hm (show matrixMoments Q ∈ fixedSizeMoments (Fin 4) d from
      ⟨Q, fun j => isStarProjection_iff'.mp (hQ j), rfl⟩))
  intro i
  apply FourStationarity.commute_of_unitary_maximum τ htr hfaith (P i)
    (∑ j, sixWeights a i j • P j) (hp i).isSelfAdjoint _ (hlocal i)
  exact isSelfAdjoint_sum _ fun j _ => (IsSelfAdjoint.all _).smul (hp j).isSelfAdjoint

/-- For self-adjoint matrices an invariant subspace gives a commuting
orthogonal projection. The invariant subspace uses ordinary coordinates. -/
theorem irreducibleFour_of_no_reducing_projection
    (P : Fin 4 → CMatrix d) (hP : ∀ i, IsMatrixProjection (P i))
    (hred : ∀ E : CMatrix d, IsStarProjection E → (∀ i, Commute (P i) E) → E = 0 ∨ E = 1) :
    IrreducibleFour P := by
  intro W hs
  let A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    W.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  let E := A.symm V.starProjection
  have he : A E = V.starProjection := A.apply_symm_apply _
  have hp : IsStarProjection E := (isStarProjection_starProjection (U := V)).map A.symm.toStarAlgHom
  have hmul (i) : E * (P i * E) = P i * E := by
    apply A.injective
    rw [map_mul, map_mul, show A.toRingEquiv E = _ from he]
    ext x : 1
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    apply Submodule.starProjection_eq_self_iff.mpr
    exact hs i (V.starProjection x).ofLp (V.starProjection_apply_mem x)
  have hcom (i) : Commute (P i) E := by
    have ht := congrArg star (hmul i)
    rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq,
      (isStarProjection_iff'.mpr (hP i)).isSelfAdjoint.star_eq, mul_assoc, hmul] at ht
    exact ht
  rcases hred E hp hcom with h | h
  · left
    rw [h, map_zero] at he
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : V.starProjection (WithLp.toLp 2 x) = WithLp.toLp 2 x :=
      Submodule.starProjection_eq_self_iff.mpr hx
    rw [← he] at hx'
    exact (congrArg WithLp.ofLp hx').symm
  · right
    rw [h, map_one] at he
    apply eq_top_iff.mpr
    intro x _
    have hx := V.starProjection_apply_mem (WithLp.toLp 2 x)
    rw [← he] at hx
    exact hx

/-- Compression to a nonzero reducing projection, with dimension and
unnormalized traces retained in order to compare objectives. -/
theorem reducing_corner_four (P : Fin 4 → CMatrix d) (hP : ∀ i, IsMatrixProjection (P i))
    (E : CMatrix d) (hE : IsStarProjection E) (hne : E ≠ 0)
    (hc : ∀ i, Commute (P i) E) :
    ∃ (r : ℕ) (N : Moments (Fin 4)), 0 < r ∧ E.trace.re = (r : ℝ) ∧
      N ∈ fixedSizeMoments (Fin 4) r ∧
      ∀ i j, (r : ℝ) * N i j = (P i * P j * E).trace.re := by
  obtain ⟨r, hr, G, _, hg, ht⟩ := exists_projection_frame hE hne
  let R (i) := P i * E
  have hp (i) : IsStarProjection (R i) := (isStarProjection_iff'.mpr (hP i)).mul hE (hc i)
  have he (i) : R i * E = R i := by rw [show R i = P i * E from rfl, mul_assoc, hE.isIdempotentElem.eq]
  let Q (i) := Gᴴ * R i * G
  refine ⟨r, matrixMoments Q, hr, by rw [ht, Complex.natCast_re], ⟨Q, ?_, rfl⟩, ?_⟩
  · exact fun i => isStarProjection_iff'.mp (frame_compression_projection G hg (hp i) (he i))
  intro i j
  have hprod : R i * R j = P i * P j * E := by
    unfold R
    rw [← Matrix.mul_assoc _ (P j) E, Matrix.mul_assoc (P i), ← (hc j).eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ E E, hE.isIdempotentElem.eq]
  unfold matrixMoments Q
  rw [frame_compression_product G hg _ _ (he i), frame_compression_trace G hg _
    (by rw [Matrix.mul_assoc, he j]), hprod, mul_div_cancel₀ _ (by positivity)]

private theorem weighted_objective_identity
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (r s t : ℝ)
    (R S T : Moments (Fin 4)) (h : ∀ i j, r * R i j + s * S i j = t * T i j) :
    r * fourObjective b a R + s * fourObjective b a S = t * fourObjective b a T := by
  have he (e) : r * edgeMoments R e + s * edgeMoments S e = t * edgeMoments T e := by
    fin_cases e <;> simp [edgeMoments, h]
  simp only [fourObjective, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm r, mul_left_comm s, mul_left_comm t, ← mul_add, h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm r, mul_left_comm s, mul_left_comm t, ← mul_add, he]

/-- A reducible tuple always admits a strictly smaller matrix model with
at least the same objective value. -/
theorem smaller_four_of_reducible (hd : 0 < d)
    (P : Fin 4 → CMatrix d) (hP : ∀ i, IsMatrixProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (hn : ¬ IrreducibleFour P) :
    ∃ (r : ℕ) (N : Moments (Fin 4)), 0 < r ∧ r < d ∧ N ∈ fixedSizeMoments (Fin 4) r ∧
      fourObjective b a (matrixMoments P) ≤ fourObjective b a N := by
  have hred := mt (irreducibleFour_of_no_reducing_projection P hP) hn
  push Not at hred
  obtain ⟨E, hE, hc, hn₀, hn₁⟩ := hred
  have hcc (i) : Commute (P i) (1 - E) := by
    show P i * (1 - E) = (1 - E) * P i
    rw [mul_sub, sub_mul, mul_one, one_mul, (hc i).eq]
  obtain ⟨r, R, hr, htr, hR, heR⟩ := reducing_corner_four P hP E hE hn₀ hc
  obtain ⟨s, S, hs, hts, hS, heS⟩ := reducing_corner_four P hP (1 - E) hE.one_sub
    (sub_ne_zero.mpr hn₁.symm) hcc
  have hrs : (r : ℝ) + (s : ℝ) = d := by
    rw [← htr, ← hts, Matrix.trace_sub, Complex.sub_re, Matrix.trace_one,
      Fintype.card_fin, Complex.natCast_re, add_sub_cancel]
  have hrs' : r + s = d := by exact_mod_cast hrs
  have hmix (i j) : (r : ℝ) * R i j + (s : ℝ) * S i j = (d : ℝ) * matrixMoments P i j := by
    rw [heR, heS, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, add_sub_cancel,
      matrixMoments, mul_div_cancel₀ _ (by positivity)]
  have hw := weighted_objective_identity b a _ _ _ _ _ _ hmix
  by_cases h : fourObjective b a (matrixMoments P) ≤ fourObjective b a R
  · exact ⟨r, R, hr, by omega, hR, h⟩
  refine ⟨s, S, hs, by omega, hS, ?_⟩
  by_contra! h'
  rw [← hrs, add_mul] at hw
  exact (add_lt_add (mul_lt_mul_of_pos_left (lt_of_not_ge h) (by positivity : 0 < (r : ℝ)))
    (mul_lt_mul_of_pos_left h' (by positivity : 0 < (s : ℝ)))).ne hw

/-- Every neighborhood of a four-moment extreme point contains the
moments of an irreducible stationary tuple, with parameters in an
arbitrary dense set indexed by an upper bound on its size. -/
theorem extreme_local_irreducible_stationary
    (Ω : ℕ → Set (Fin 6 → ℝ)) (hdense : ∀ D, 0 < D → Dense (Ω D))
    {U : Set (Moments (Fin 4))} (hU : IsOpen U)
    {M : Moments (Fin 4)}
    (hM : M ∈ {N : Moments (Fin 4) | MatrixApproximable N}.extremePoints ℝ)
    (hMU : M ∈ U) :
    ∃ (D k : ℕ) (a : Fin 6 → ℝ) (P : Fin 4 → CMatrix k),
      0 < k ∧ k ≤ D ∧ a ∈ Ω D ∧ (∀ i, IsMatrixProjection (P i)) ∧
      IrreducibleFour P ∧ StationaryFour a P ∧ matrixMoments P ∈ U := by
  classical
  obtain ⟨D, b, a, N, hd, ha, hN, hsep⟩ :=
    extreme_local_four_objective Ω hdense hU hM hMU
  let Good (k : ℕ) := 0 < k ∧ ∃ X ∈ fixedSizeMoments (Fin 4) k,
    fourObjective b a N ≤ fourObjective b a X
  have hD : Good D := ⟨hd, N, hN, le_rfl⟩
  have hex : ∃ k, Good k := ⟨D, hD⟩
  let k := Nat.find hex
  have hk : Good k := Nat.find_spec hex
  obtain ⟨hk₀, X, hX, hscore⟩ := hk
  obtain ⟨Y, hY, hmax⟩ := (fixedSizeMoments_compact (Fin 4) k).exists_isMaxOn
    ⟨X, hX⟩ (fourObjective_continuous b a).continuousOn
  obtain ⟨P, hp, rfl⟩ := hY
  have hle := hscore.trans (hmax hX)
  refine ⟨D, k, a, P, hk₀, Nat.find_min' hex hD, ha, hp, ?_,
    stationaryFour_of_maximum hk₀ P hp b a hmax, ?_⟩
  · by_contra hn
    obtain ⟨r, R, hr, hrk, hR, hle'⟩ := smaller_four_of_reducible hk₀ P hp b a hn
    exact Nat.find_min hex hrk ⟨hr, R, hR, hle.trans hle'⟩
  · by_contra hn
    exact (hsep _ (matrixRealizable_approximable _ ⟨k, hk₀, P, hp, rfl⟩) hn).not_ge hle

end SynchronousBinary.Tsirelson
