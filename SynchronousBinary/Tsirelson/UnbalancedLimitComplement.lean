import SynchronousBinary.Tsirelson.UnbalancedLimit
import SynchronousBinary.Tsirelson.Moments
import Mathlib.Analysis.Convex.Extreme

/-! Complementing any selection of projections acts by an affine involution
on the moments. This is used in Sections 3.4 and 3.6. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

variable {ι : Type*}

/-- Keep the projections marked true and complement those marked false. -/
def complementMoments (b : ι → Bool) (M : Moments ι) : Moments ι :=
  fun i j => binaryTable M i j (b i) (b j)

theorem complementMoments_involution (b : ι → Bool) (M : Moments ι) :
    complementMoments b (complementMoments b M) = M := by
  funext i j
  cases hi : b i <;> cases hj : b j <;>
    simp [complementMoments, hi, hj, binaryTable] <;> ring

theorem complementMoments_affine (b : ι → Bool) (M N : Moments ι) (t : ℝ) :
    complementMoments b (t • M + (1-t) • N) =
      t • complementMoments b M + (1-t) • complementMoments b N := by
  funext i j
  exact binaryTable_affine M N t i j _ _

theorem complementMoments_diagonal (b : ι → Bool) (M : Moments ι) (i : ι) :
    complementMoments b M i i = if b i then M i i else 1 - M i i := by
  cases hi : b i <;> simp [complementMoments, hi, binaryTable]

theorem complementMoments_bias (b : ι → Bool) (M : Moments ι) (i : ι) :
    (complementMoments b M i i - 1/2)^2 = (M i i - 1/2)^2 := by
  rw [complementMoments_diagonal]
  split <;> ring

theorem complementMoments_fixedSize (b : ι → Bool) {M : Moments ι} {d : ℕ} (hd : 0 < d)
    (hm : M ∈ fixedSizeMoments ι d) : complementMoments b M ∈ fixedSizeMoments ι d := by
  obtain ⟨P, hp, rfl⟩ := hm
  let Q (i) := if b i then P i else 1 - P i
  refine ⟨Q, ?_, ?_⟩
  · intro i
    unfold Q
    split
    · exact hp i
    · exact isStarProjection_iff'.mp (isStarProjection_iff'.mpr (hp i)).one_sub
  funext i j
  let τ := normalizedMatrixTrace d hd
  have h := trace_binary_complements τ.toAddHom τ.normalized (P i) (P j)
  change binaryTable (fun k l => τ.toAddHom (P k * P l)) i j (b i) (b j) =
    τ.toAddHom (Q i * Q j)
  cases hi : b i <;> cases hj : b j <;>
    simp only [Q, hi, hj, binaryTable, Bool.false_eq_true, ↓reduceIte, (hp i).1,
      (hp j).1, h.1, h.2.1, h.2.2]

variable [Fintype ι]

theorem complementMoments_approximable (b : ι → Bool) {M : Moments ι}
    (hm : MatrixApproximable M) : MatrixApproximable (complementMoments b M) := by
  intro ε hε
  obtain ⟨N, ⟨d, hd, hN⟩, he⟩ := hm (ε/4) (by positivity)
  refine ⟨complementMoments b N, ⟨d, hd, complementMoments_fixedSize b hd hN⟩, ?_⟩
  intro i j
  exact (binaryTable_error M N (ε/4) (by positivity)
    (fun i j => (he i j).le) i j (b i) (b j)).trans_lt (by linarith)

theorem complementMoments_extreme (b : ι → Bool) {M : Moments ι}
    (hm : M ∈ {N : Moments ι | MatrixApproximable N}.extremePoints ℝ) :
    complementMoments b M ∈ {N : Moments ι | MatrixApproximable N}.extremePoints ℝ := by
  refine ⟨complementMoments_approximable b hm.1, ?_⟩
  intro X hX Y hY hseg
  obtain ⟨t, u, ht, hu, htu, hXY⟩ := hseg
  have hu' : u = 1 - t := by linarith
  subst u
  have hx : complementMoments b X = M := by
    apply hm.2 (complementMoments_approximable b hX) (complementMoments_approximable b hY)
    refine ⟨t, 1-t, ht, hu, htu, ?_⟩
    rw [← complementMoments_affine, hXY, complementMoments_involution]
  rw [← hx, complementMoments_involution]

theorem D_four_eq_approximable : D 4 = {N : Moments (Fin 4) | MatrixApproximable N} := by
  ext N
  exact ⟨E_four _, fun h => (binary_commuting_iff N).mp
    (Cqa_sub_Cqc 4 ((binary_approx_iff N).mpr h))⟩

theorem complementMoments_extreme_D (b : Fin 4 → Bool) {M : Moments (Fin 4)}
    (hm : M ∈ (D 4).extremePoints ℝ) :
    complementMoments b M ∈ (D 4).extremePoints ℝ := by
  rw [D_four_eq_approximable] at hm ⊢
  exact complementMoments_extreme b hm

end SynchronousBinary.Tsirelson
