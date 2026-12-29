import SynchronousBinary.Tsirelson.EmbeddingBridge
import SynchronousBinary.Tsirelson.DualShift

/-! Center the scalar objective after applying the comparison on the
fixed factor. Equality of the law at degree two cancels the correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Restricted
open AppendixB Response Dual.Clusters
open _root_.SynchronousBinary.Tsirelson.Dual
open scoped ComplexOrder CStarAlgebra

theorem shifted_factor_clusters (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (chart : Charts (subtractMean K) p κ F) (hκ : StrictMono κ) (hK : BlockTransfers K) :
    FactorClusters (diagonalForm F) := by
  intro X hX hf hn ha Z hz h0
  have h5 : 0 < 5 := by decide
  let Y := X.amp 5 h5
  let q := (X.matrixEquiv 5 h5).symm
  have hdec : Decomposition q.toStarAlgHom Y.tr X.tr.toLinearMap := by
    intro T
    have h := X.matrix_trace 5 h5 (q T)
    unfold q at h
    rw [StarAlgEquiv.apply_symm_apply] at h
    have he := congrArg Complex.re h
    norm_num [Complex.re_sum,Complex.div_natCast_re] at he
    change 5 * ((X.amp 5 h5).tr T).re = ∑ i, (X.tr (q T i i)).re
    rw [he]
    unfold q
    ring
  have ht : AmplificationTest Y.tr 5 :=
    X.amp_test 5 h5 ((test_iff_amplificationTest X 5).mp ha)
  exact comparison p X.tr Z κ F X.one hz hκ
    (trials_of_comparison (subtractMean K) p κ F chart X.tr Y.tr q X.one Y.one Y.cyc
      (X.amp_faithful 5 h5 hf) hdec
      (fun _ hs => by
        obtain ⟨w,hw,hl,hcost⟩ := Restricted.competitor K hK Y.M Y.tr Y.one Y.cyc
          (X.amp_faithful 5 h5 hf) (X.amp_normal 5 h5 hn) (X.amp_factor 5 h5 hX) ht hs
        refine ⟨w,hw,hl,?_⟩
        rw [objective_center,objective_center,hl]
        exact sub_le_sub hcost le_rfl) Z hz h0)

/-- The remaining two analytic inputs are the mixed-coefficient limit
for the restricted scalar faces and the signed Taylor expansion. -/
theorem shifted_factor_cycle_of_charts (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (chart : Charts (subtractMean K) p κ F) (hκ : StrictMono κ)
    (sym : ∀ i j, diagonalForm F i j = diagonalForm F j i)
    (signs : ∀ i, Dual.diff (diagonalForm F) i (i+2) < 0)
    (hK : Band.MixedLimits (fun _ => FaceTransfers) K) : FactorFiveCycle :=
  factor_cycle_of_clusters (diagonalForm F) sym signs
    (shifted_factor_clusters K p κ F chart hκ (block_transfers_of_limits hK))

theorem theorem_1_2_of_shifted_charts {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : VonNeumannProjection.NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra)
    (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (chart : Charts (subtractMean K) p κ F) (hκ : StrictMono κ)
    (sym : ∀ i j, diagonalForm F i j = diagonalForm F j i)
    (signs : ∀ i, Dual.diff (diagonalForm F) i (i+2) < 0)
    (hK : Band.MixedLimits (fun _ => FaceTransfers) K) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_cycle N τ hτ htr hf hn hsep
    (shifted_factor_cycle_of_charts K p κ F chart hκ sym signs hK)

end SynchronousBinary.Tsirelson.Restricted
