import SynchronousBinary.Tsirelson.DualTrace
import SynchronousBinary.Tsirelson.DualGrowth
import SynchronousBinary.VonNeumannPositiveNormality

/-! §16.2. From a fixed finite-support witness for failure of cycle
transfer to a zero-sum witness for the form M. The competitor may be any
tracial matrix quotient, including one with bounded matrix dimensions. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual
open MatrixAnalysis Filter VonNeumannProjection
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)

abbrev Limit (d : ℕ → ℕ) := MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)

def Matches (X : Ix → A) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (Y : Ix → Limit d) : Prop :=
  (∀ i, IsSelfAdjoint (Y i)) ∧ ∀ i (k : ℕ),
    (matrixUltratrace d hd (hyperfilter ℕ) (Y i ^ k)).re = (τ (X i ^ k)).re

/-- Given an input tuple with a positive gap against every comparison,
the five signs yield the witness of Lemma 16.2. The input law is expressed
as a finite spectral staircase, and the output laws are encoded by equality
of every real power moment. -/
theorem matrix_limit_gap (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (M : Coeff) (sym : ∀ i j, M i j = M j i) (signs : ∀ i, diff M i (i+2) < 0)
    (X : Ix → A) (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, FiniteSteps (X i))
    {η : ℝ} (hη : 0 < η)
    (gap : ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : Ix → Limit d),
      Matches τ X d hd Y → trCycle τ X + η ≤ trCycle (matrixUltratrace d hd (hyperfilter ℕ)) Y) :
    ∃ Z : Ix → A, (∀ i, IsSelfAdjoint (Z i)) ∧ (∑ i, Z i) = 0 ∧ 0 < 2 * η ∧
      ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Z' : Ix → Limit d),
      Matches τ Z d hd Z' → (∑ i, Z' i) = 0 →
      trScore τ M Z + 2 * η ≤ trScore (matrixUltratrace d hd (hyperfilter ℕ)) M Z' := by
  obtain ⟨D⟩ := cycle_data M sym signs
  let Z := dualTuple D X hx
  have hZ (i : Ix) : IsSelfAdjoint (Z i) := (lap D.p (scale D.a (input X hx)) i).property
  refine ⟨Z, hZ, dualTuple_zero D X hx, by positivity, ?_⟩
  rintro d hd Z' ⟨hz', hm⟩ h0
  let U := hyperfilter ℕ
  let g := large d
  let hg (i : ℕ) := large_pos d i hd
  obtain ⟨F, hf⟩ := growing_map d hd U
  obtain ⟨N, θ, G, _, hdiff, h1, htr, _, hn, hG⟩ :=
    exists_diffuse_matrix_ultraproduct_factor g hg U Nat.hyperfilter_le_atTop
      (large_grows d U hd Nat.hyperfilter_le_atTop)
  let W (i : Ix) := G (F (Z' i))
  have hw (i : Ix) : IsSelfAdjoint (W i) := ((hz' i).map F).map G
  have hw0 : ∑ i, W i = 0 := by
    change (∑ i, G (F (Z' i))) = 0
    rw [← map_sum, ← map_sum F, h0, map_zero, map_zero]
  have hwm (i : Ix) (k : ℕ) : (θ (W i ^ k)).re = (τ (Z i ^ k)).re := by
    unfold W
    rw [← map_pow, ← map_pow, hG]
    exact (congrArg Complex.re (hf _)).trans (hm i k)
  obtain ⟨Y, hy, hl, hc⟩ := diffuse_comparison τ N θ hτ ht h1 htr
    (positive_normality_implies_projection_normality N θ hn) hdiff D X hx hs W hw hw0 hwm
  let Y' (i : Ix) := G.symm (Y i)
  have hm' : Matches τ X g hg Y' := by
    refine ⟨fun i => (hy i).map G.symm, fun i k => ?_⟩
    change (matrixUltratrace g hg U (G.symm (Y i) ^ k)).re = _
    rw [← hG, map_pow, G.apply_symm_apply]
    exact hl i k
  have he : trCycle (matrixUltratrace g hg U) Y' = trCycle θ Y := by
    unfold trCycle Y'
    exact Finset.sum_congr rfl fun i _ => by rw [← hG, map_mul,
      G.apply_symm_apply, G.apply_symm_apply]
  have he' : trScore θ M W = trScore (matrixUltratrace d hd U) M Z' := by
    unfold trScore W
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_mul, ← map_mul, hG]
    exact congrArg (fun z : ℂ => M i j * z.re) (hf _)
  have hgap : trCycle τ X + η ≤ trCycle θ Y := (gap g hg Y' hm').trans_eq he
  rw [he'] at hc
  change 2 * (trCycle θ Y - trCycle τ X) ≤
    trScore (matrixUltratrace d hd U) M Z' - trScore τ M Z at hc
  change trScore τ M Z + 2 * η ≤ trScore (matrixUltratrace d hd U) M Z'
  linarith only [hgap, hc]

end SynchronousBinary.Tsirelson.Dual
