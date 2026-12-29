import SynchronousBinary.Tsirelson.CentralCutBlock
import Mathlib.Analysis.LocallyConvex.Separation

/-! Section 17. Matrix approximation in all amplifications passes to
normalized central cuts. In fact the proof first treats tuples supported
in an arbitrary corner, using a scalar matrix filler on its complement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace SynchronousBinary.Tsirelson
open Matrix MatrixAnalysis Amplify CentralCut

/-- The filler can be chosen arbitrarily close to the matrix supremum.
Equivalently one may pass to the closure and take an actual maximizer. -/
theorem matrix_filler_cancellation {ι : Type*} [Fintype ι] {M : Moments ι}
    {w : ℝ} (hw : 0 < w)
    (hm : ∀ N : Moments ι, MatrixRealizable N →
      MatrixApproximable (w • M + (1-w) • N)) :
    MatrixApproximable M := by
  let K : Set (Moments ι) := {N | MatrixApproximable N}
  have hK : IsCompact K := matrixApproximable_isCompact
  have he : K.Nonempty := by
    refine ⟨0, matrixRealizable_approximable _ ⟨1, by decide, fun _ => 0, ?_, ?_⟩⟩
    · simp [IsMatrixProjection]
    · ext i j
      simp [matrixMoments]
  by_contra hn
  obtain ⟨f, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (matrixApproximable_convex (ι := ι)) hK.isClosed hn
  obtain ⟨N, hN, hmax⟩ := hK.exists_isMaxOn he f.continuous.continuousOn
  let g (X : Moments ι) := w • M + (1-w) • X
  have hg : Continuous g := by unfold g; fun_prop
  have h : g N ∈ K := by
    apply (closure_minimal (s := {L : Moments ι | MatrixRealizable L}) (t := g ⁻¹' K)
      (fun L hL => hm L hL) (hK.isClosed.preimage hg))
    exact (matrixApproximable_iff_mem_closure N).mp hN
  have hlt := (hsep N hN).trans hr
  have hle : f (g N) ≤ f N := hmax h
  simp only [g, map_add, map_smul, smul_eq_mul] at hle
  linarith only [hle, mul_pos hw (sub_pos.mpr hlt)]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {m k : ℕ}

/-- The condition in Theorem 1.2 also tests arbitrary positive-trace corners
of arbitrary amplifications with the normalized corner trace. -/
theorem AmplificationTest.corner (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ha : AmplificationTest τ m) (hk : 0 < k)
    (E : Block k A) (he : IsStarProjection E) {w : ℝ} (hw : 0 < w) (ht : τ E.trace = w)
    (P : Fin m → Block k A) (hp : ∀ i, IsStarProjection (P i))
    (hs : ∀ i, P i * E = P i) :
    MatrixApproximable (fun i j => (τ (P i * P j).trace).re / w) := by
  have hl (i) : E * P i = P i := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, (hp i).isSelfAdjoint.star_eq]
      using congrArg star (hs i)
  apply matrix_filler_cancellation (w := w/k) (by positivity)
  rintro _ ⟨d, hd, Q, hq, rfl⟩
  let V (i) := repack A d k (paste E (P i) (Q i))
  have hv (i) : IsStarProjection (V i) := (paste_projection he (hp i)
    (isStarProjection_iff'.mpr (hq i)) (hs i) (hl i)).map (repack A d k)
  have h := ha (d*k) (Nat.mul_pos hd hk) V hv
  convert h using 1
  funext i j
  exact (pasted_moment τ h1 hd hk he (hs i) (hl j) (Q i) (Q j) w hw ht).symm

/-- Multiplication by a central cut preserves the amplification test
when the trace is divided by the mass of the cut. -/
theorem AmplificationTest.central_cut (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ha : AmplificationTest τ m) (e : A) (he : IsStarProjection e)
    (hc : ∀ x : A, Commute e x) {w : ℝ} (hw : 0 < w) (ht : τ e = w) :
    AmplificationTest (fun x => τ (e * x) / (w : ℂ)) m := by
  intro k hk P hp
  let E : Block k A := Matrix.diagonal (fun _ => e)
  have hel (X : Block k A) (i j) : (E * X) i j = e * X i j := diagonal_mul _ _ _ _
  have her (X : Block k A) (i j) : (X * E) i j = X i j * e := mul_diagonal _ _ _ _
  have hcomm (X : Block k A) : Commute E X := by
    apply Matrix.ext
    intro i j
    rw [hel, her, (hc _).eq]
  have hE : IsStarProjection E := by
    apply isStarProjection_iff'.mpr
    constructor
    · simp [E, Matrix.diagonal_mul_diagonal, he.isIdempotentElem.eq]
    · simp [E, Matrix.star_eq_conjTranspose,
        he.isSelfAdjoint.star_eq]
  have ht' : τ E.trace = (((k : ℝ)*w : ℝ) : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [map_sum]
    simp [E, ht]
  have H := AmplificationTest.corner τ h1 ha hk E hE (by positivity) ht'
    (fun i => E * P i) (fun i => hE.mul (hp i) (hcomm _)) (fun i => by
      rw [mul_assoc, ← (hcomm _).eq, ← mul_assoc, hE.isIdempotentElem.eq])
  convert H using 1
  funext i j
  have heq : E * P i * (E * P j) = E * (P i * P j) := by
    rw [← mul_assoc, mul_assoc E (P i), ← (hcomm _).eq,
      ← mul_assoc, hE.isIdempotentElem.eq, mul_assoc]
  rw [heq]
  unfold Matrix.trace Matrix.diag
  rw [map_sum, ← Finset.sum_div, Complex.div_natCast_re, Complex.div_ofReal_re]
  simp only [hel, div_div, mul_comm]

end SynchronousBinary.Tsirelson
