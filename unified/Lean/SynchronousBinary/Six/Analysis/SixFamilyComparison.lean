import SynchronousBinary.Six.Pencils.SixPencilObstruction
import SynchronousBinary.Matrix.Spectral.MatrixMomentConvexity
import SynchronousBinary.Six.Pencils.SixSupportSeparation
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Finite-dimensional support comparisons used when taking the small perturbations
in `quotient.tex` and `tangent.tex`. Both score coefficients and competitors may
vary. Compactness of the actual matrix moment closure, not pointwise convergence
of maximizing tuples, gives the closedness statement. -/
noncomputable section
namespace SynchronousBinary.Six
open Set Filter MatrixAnalysis
open scoped Topology ComplexOrder
variable {I : Type*} [Fintype I]

/-- Coefficients of ordered pair terms and of the separate marginal terms. -/
abbrev Weights (I : Type*) := Moments I × (I → ℝ)

def score (w : Weights I) (m : Moments I) : ℝ :=
  (∑ i, ∑ j, w.1 i j * m i j) + ∑ i, w.2 i * m i i

def Dominated (m : Moments I) (w : Weights I) : Prop :=
  ∃ q : Moments I, MatrixApproximable q ∧ score w m ≤ score w q

lemma score_continuous : Continuous (fun p : Weights I × Moments I => score p.1 p.2) := by
  unfold score; fun_prop

lemma dominated_closed (m : Moments I) : IsClosed {w : Weights I | Dominated m w} := by
  let K := {q : Moments I | MatrixApproximable q}
  let : CompactSpace K := isCompact_iff_compactSpace.mp matrixApproximable_isCompact
  let S := {p : Weights I × K | score p.1 m ≤ score p.1 p.2.val}
  have hS : IsClosed S := isClosed_le (score_continuous.comp (continuous_fst.prodMk continuous_const))
    (score_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have : {w : Weights I | Dominated m w} = Prod.fst '' S := by
    ext w
    constructor
    · rintro ⟨q, hq, he⟩; exact ⟨⟨w, ⟨q, hq⟩⟩, he, rfl⟩
    · rintro ⟨⟨_, q⟩, he, rfl⟩; exact ⟨q, q.property, he⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hS

lemma Dominated.limit {κ : Type*} {L : Filter κ} [L.NeBot] {w : κ → Weights I} {w₀ : Weights I}
    {m : Moments I} (hw : Tendsto w L (𝓝 w₀)) (h : ∀ᶠ k in L, Dominated m (w k)) : Dominated m w₀ :=
  (dominated_closed m).mem_of_tendsto hw h

lemma Dominated.smul {m : Moments I} {w : Weights I} (h : Dominated m w) {c : ℝ} (hc : 0 ≤ c) :
    Dominated m (c • w) := by
  obtain ⟨q, hq, hs⟩ := h
  refine ⟨q, hq, ?_⟩
  have E (n : Moments I) : score (c • w) n = c*score w n := by
    simp only [score, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_add]
  simpa only [E] using mul_le_mul_of_nonneg_left hs hc

/-- The ordered-pair convention in `eq:family`, divided by two. The freely chosen
marginal coefficients already include this normalization. -/
def dividedWeights (x t u y b : I → ℝ) : Weights I :=
  ⟨fun i j => (1/2:ℝ)*t i*t j*(2*((u i-u j)/(x i-x j))+((y i-y j)/(x i-x j))^2), b⟩

/-- Exactly the difficult direction of the manuscript's divided-difference
support comparison: every source value is dominated in the closed matrix set. -/
def FamilyComparison : Prop :=
  ∀ (I : Type) [Fintype I] (M : FiniteModel) (P : I → M.algebra.toStarSubalgebra),
    (∀ i, IsStarProjection (P i)) → ∀ x t u y b : I → ℝ, Function.Injective x → (∀ i, 0 < t i) →
    Dominated (fun i j => (M.trace (P i*P j)).re) (dividedWeights x t u y b)

/-- Allowing zero weights is a closure operation, not an extra score assumption. -/
theorem FamilyComparison.nonnegative_weights (h : FamilyComparison) {J : Type} [Fintype J]
    (M : FiniteModel) (P : J → M.algebra.toStarSubalgebra) (hp : ∀ j, IsStarProjection (P j))
    (x t u y b : J → ℝ) (hx : Function.Injective x) (ht : ∀ j, 0 ≤ t j) :
    Dominated (fun i j => (M.trace (P i*P j)).re) (dividedWeights x t u y b) := by
  let W (s : ℝ) := dividedWeights x (fun j => t j+s) u y b
  have ct : Continuous W := by unfold W dividedWeights; fun_prop (disch := aesop)
  have base : W 0 = dividedWeights x t u y b := by simp [W]
  rw [← base]
  apply Dominated.limit (L := 𝓝[>] (0:ℝ)) (ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with s hs
  exact h J M P hp x _ u y b hx (fun j => add_pos_of_nonneg_of_pos (ht j) hs)

/-- A finite list of real sites can be split into distinct sites along a line,
for all sufficiently small positive perturbations, even with coincident sites. -/
lemma eventually_injective_sites (x : I → ℝ) : ∃ v : I → ℝ,
    ∀ᶠ s : ℝ in 𝓝[>] 0, Function.Injective (fun i => x i+s*v i) := by
  classical
  let v (i : I) : ℝ := (Fintype.equivFin I i).val
  have hv : Function.Injective v := fun i j hij => (Fintype.equivFin I).injective
    (Fin.ext (Nat.cast_injective (R := ℝ) hij))
  refine ⟨v, ?_⟩
  simp only [Function.Injective]
  apply Filter.eventually_all.mpr; intro i
  apply Filter.eventually_all.mpr; intro j
  by_cases eq : x i = x j
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with s hs he
    exact hv (mul_left_cancel₀ (ne_of_gt hs) (add_left_cancel (eq ▸ he)))
  · have h : Continuous (fun s : ℝ => (x i+s*v i) - (x j+s*v j)) := by fun_prop
    have nz : (fun s : ℝ => (x i+s*v i) - (x j+s*v j)) 0 ≠ 0 := by simpa using sub_ne_zero.mpr eq
    have hev := (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).eventually (isOpen_ne.mem_nhds nz)
    filter_upwards [hev] with s hne he
    exact False.elim (hne (sub_eq_zero.mpr he))

end SynchronousBinary.Six
