import SynchronousBinary.Tsirelson.EmbeddingLocal
import SynchronousBinary.Tsirelson.EmbeddingNested
import SynchronousBinary.Tsirelson.DualWitness
import SynchronousBinary.Tsirelson.ResponseSelection
import SynchronousBinary.Tsirelson.ScalarTraceComparison

/-! §§16–17. The ordered-cluster comparison can be localized to factors
whose amplifications pass the five-projection test. No unrestricted
approximation hypothesis is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson
open VonNeumannProjection VonNeumannFactor MatrixSpectral
open scoped ComplexOrder

namespace Restricted.Space

variable (X : Space) (k : ℕ) (hk : 0 < k)

theorem amp_factor (h : IsFactor X.M) : IsFactor (X.amp k hk).M :=
  ScalarTrace.amplification_factor X.M h

theorem amp_trace (Y : (X.amp k hk).Alg) :
    (X.amp k hk).tr Y = (k:ℂ)⁻¹ *
      representedTrace (HilbertMatrix.amplificationEquiv X.M) X.tr Y := rfl

theorem amp_faithful (hf : ∀ a, X.tr (star a*a) = 0 → a = 0) :
    ∀ a, (X.amp k hk).tr (star a*a) = 0 → a = 0 := by
  intro a ha
  rw [amp_trace] at ha
  exact AmplifiedTrace.faithful X.M X.tr hf a ((mul_eq_zero.mp ha).resolve_left
    (inv_ne_zero (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)))

theorem amp_normal (hn : NormalOnPositive X.M X.tr) :
    NormalOnPositive (X.amp k hk).M (X.amp k hk).tr := by
  apply normal_positive_of_scaled_starEquiv (StarAlgEquiv.refl ℂ (X.amp k hk).Alg)
    (representedTrace (HilbertMatrix.amplificationEquiv X.M) X.tr) (X.amp k hk).tr
    (k:ℝ)⁻¹ (by positivity) _ (AmplifiedTrace.normal X.M X.tr hn)
  intro a
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  exact X.amp_trace k hk a

end Restricted.Space

/-- §16.3 restricted to the tracial ultraproduct test of §4.2. -/
def FactorClusters (M : Dual.Coeff) : Prop :=
  ∀ X : Restricted.Space.{0}, IsFactor X.M →
    (∀ a, X.tr (star a*a)=0 → a=0) → NormalOnPositive X.M X.tr →
    Restricted.Test X 5 → ∀ Z : Fin 5 → X.Alg, (∀ i, IsSelfAdjoint (Z i)) →
    (∑ i, Z i) = 0 → Response.ClusterComparison X.tr M Z

theorem factor_cycle_of_clusters (M : Dual.Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (h : FactorClusters M) :
    FactorFiveCycle := by
  intro K hK hI hC N ν hN hu ht hf hn _ ha k hk
  let X : Restricted.Space := ⟨K,N,ν,hu,ht⟩
  let Y := X.amp k hk
  have hY : Restricted.Test Y 5 :=
    (Restricted.test_iff_amplificationTest Y 5).mpr (X.amp_test k hk ha)
  have comparison := h Y (X.amp_factor k hk hN) (X.amp_faithful k hk hf)
    (X.amp_normal k hk hn) hY
  have transfer : Weighted.Transfers Y.tr.toLinearMap (fun _ : Fin 5 => 1) := by
    apply Dual.transfer_of_no_gap Y.M Y.tr Y.one Y.cyc M sym signs
    rintro ⟨Z,η,hz,h0,hη,hgap⟩
    obtain ⟨d,hd,W,hw,hw0,hq⟩ :=
      Response.extract_competitor Y.tr Y.one M Z (comparison Z hz h0)
    exact (lt_add_of_pos_right _ hη).not_ge ((hgap d hd W hw hw0).trans hq)
  apply LocalCycle.pullback (X.matrixEquiv k hk).toStarAlgHom _ transfer
  intro Z
  rw [LocalCycle.tr_apply,Fintype.card_fin]
  exact X.matrix_trace k hk Z

/-- After the five signs have been certified, only the ordered comparison
for the restricted family of factors is needed. -/
theorem theorem_1_2_of_factor_clusters {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra)
    (M : Dual.Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (h : FactorClusters M) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_cycle N τ hτ htr hf hn hsep (factor_cycle_of_clusters M sym signs h)

end SynchronousBinary.Tsirelson

