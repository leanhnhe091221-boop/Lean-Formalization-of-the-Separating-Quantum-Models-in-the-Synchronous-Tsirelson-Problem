import SynchronousBinary.Tsirelson.DualCharts
import SynchronousBinary.Tsirelson.Reduction

/-! §16.3. From the local charts and symmetry transfer to the cycle
comparison. One comparison on the actual amplified source suffices, so
the statement can also be used with a fixed algebra. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open AppendixB Topology

variable {A V : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]

theorem trials_of_comparison (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (chart : Charts K p κ F)
    (τ : A →ₚ[ℂ] ℂ) (θ : V →ₚ[ℂ] ℂ) (q : V ≃⋆ₐ[ℂ] Physical A)
    (hτ : τ 1 = 1) (hθ : θ 1 = 1) (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hq : Decomposition q.toStarAlgHom θ τ.toLinearMap)
    (cmp : ∀ S : Fin 4 → V, Symmetries S →
      ∃ w ∈ Band.matrixLimits, (∀ k : ℕ, (w.2.trace ((∑ i, Band.reflection w i)^k)).re =
        (θ ((∑ i, S i)^k)).re) ∧ objective K w.2.trace (Band.reflection w) ≤ objective K θ S)
    (Z : Ix → A) (hz : ∀ i, IsSelfAdjoint (Z i)) (h0 : (∑ i, Z i) = 0) :
    Trials p τ Z κ F := by
  let D := blocks p Z
  let X := diagonalSource q D
  let R := ‖D‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hle : ‖D‖ ≤ R := le_add_of_nonneg_right zero_le_one
  have hD : ∀ i, IsSelfAdjoint (D i) := blocks_sa p hz
  have hx : IsSelfAdjoint X := source_sa q hD
  have hm : Mixture τ θ D X := source_mixture q τ θ hq D
  have hb : ‖X‖ ≤ R := (mixture_norm τ θ hτ hθ faith hD hx hm).trans hle
  have hs : (∑ i, units (basisUnits q) X i i) = 0 := source_zero q (blocks_sum p h0)
  obtain ⟨c,C,ε,hε,hchart⟩ := chart R hR
  let t (n : ℕ) := ε / 2 * (1 / ((n:ℝ) + 1))
  have ht (n) : 0 < t n := by unfold t; positivity
  have ht' (n) : t n < ε := by
    have h : 1 / ((n:ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h) (by linarith)
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε/2)
  refine ⟨5*R,2*C,t,by positivity,ht,ht₀,?_⟩
  intro n
  obtain ⟨S,hS,hSX,hscore⟩ := (hchart θ hθ cyc faith (t n) (ht n) (ht' n)).1
    (basisUnits q) (basis_units q) X hx hb hs
  obtain ⟨w,hw,hl,hcost⟩ := cmp S hS
  rw [hSX] at hl
  let T := Band.reflection w
  let Y := unshift (4/5) (t n) (∑ i, T i)
  have hT : Symmetries T := Band.reflection_spec w
  have hy : IsSelfAdjoint Y := unshift_sa (symmetry_sum hT) _ _
  have hmy : Mixture τ w.2.trace D Y :=
    affine_pullback τ θ w.2.trace hm (ht n) hl
  have hbound : ‖Y‖ ≤ R := (mixture_norm τ w.2.trace hτ w.2.normalized w.2.faithful
    hD hy hmy).trans hle
  obtain ⟨E,W,hE,hW,hsum,hmatch,hscore'⟩ :=
    (hchart w.2.trace w.2.normalized w.2.cyclic w.2.faithful (t n) (ht n) (ht' n)).2
      T hT Y hy hbound (shift_unshift _ _ (ht n) _).symm
  have hmw : Mixture τ w.2.trace D W := by intro k; rw [hmatch,hmy]
  have hbw : ‖W‖ ≤ R := (mixture_norm τ w.2.trace hτ w.2.normalized w.2.faithful
    hD hW hmw).trans hle
  obtain ⟨d,hd,f,hf⟩ := hw
  refine ⟨_,_,trial_of_units E w.2.trace w.2.cyclic d hd f hf p κ F (prescribed p τ Z)
    W hE hW hsum hmw hbw,?_⟩
  unfold Expansion at hscore hscore'
  dsimp only [X,D] at hscore
  rw [source_slope q τ θ hq,source_curvature q τ θ hq] at hscore
  exact taylor_comparison _ _ _ _ _ _ _ _ _ (ht n) hcost hscore hscore'

theorem ordered_clusters (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (chart : Charts K p κ F) (hκ : StrictMono κ) (hK : Band.ReflectionTransfer K) :
    OrderedClusters (diagonalForm F) := by
  intro H hH hI hC N τ hτ ht hf hn _ Z hz h0
  obtain ⟨G,hG,hIG,hCG,M,θ,q,hθ,cyc,faith,hn',hfin,hq⟩ :=
    amplification_model N τ hτ ht hf hn 5 (by norm_num)
  have hdec : Decomposition q.toStarAlgHom θ τ.toLinearMap := by
    intro Y
    have h := congrArg Complex.re (hq Y)
    norm_num [Complex.re_sum] at h
    exact h
  exact comparison p τ Z κ F hτ hz hκ
    (trials_of_comparison K p κ F chart τ θ q hτ hθ cyc faith hdec
      (fun _ hs => competitor K hK M θ hθ cyc faith hn' hfin hs) Z hz h0)

end SynchronousBinary.Tsirelson.Dual.Clusters
