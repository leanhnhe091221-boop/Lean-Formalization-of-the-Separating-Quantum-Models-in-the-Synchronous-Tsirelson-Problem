import SynchronousBinary.Tsirelson.ThresholdRelease
import SynchronousBinary.Tsirelson.BandOperators
import SynchronousBinary.TraceFiniteness

/-! Actual matrix-limit competitors for the spectral objective. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open MatrixAnalysis Band Filter
open scoped ComplexOrder

open scoped CStarAlgebra

def SpectralTransfer (n : ℕ) (C : Moments (Fin 4)) (b : Fin 4 → ℝ)
    (a : ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ z : System, ∃ w ∈ matrixLimits,
    thresholdScore w.2.trace C b a y w.2.projections ≤
      thresholdScore z.2.trace C b a y z.2.projections

namespace Positions
variable {n : ℕ} (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ)
    (b : Fin 4 → ℝ) (ℓ : ℝ)
def cutBlock : Fin 4 → Fin 4 → ℝ := fun i j => C i.castSucc j.castSucc

def tuple (z : System) (U : Fin n → z.2.algebra.toStarSubalgebra) : Moments (K n) :=
  let P := Sum.elim z.2.projections U
  fun i j => (z.2.trace (P i * P j)).re

def realize (z : System) (U : Fin n → z.2.algebra.toStarSubalgebra) (hu : ∀ i, IsStarProjection (U i)) :
    NormalTracialRealization (tuple z U) where
  Hilbert := z.2.Hilbert
  algebra := z.2.algebra
  trace := z.2.trace
  normalized := z.2.normalized
  cyclic := z.2.cyclic
  faithful := z.2.faithful
  normal := z.2.normal
  finite := z.2.finite
  projections := Sum.elim z.2.projections U
  isProjection i := by cases i; exact z.2.isProjection _; exact hu _
  moments _ _ := rfl

theorem from_approx {Y : Moments (K n)} (hy : MatrixApproximable Y) :
    ∃ w ∈ matrixLimits, ∃ V : Fin n → w.2.algebra.toStarSubalgebra,
    (∀ k, IsStarProjection (V k)) ∧ tuple w V = Y := by
  obtain ⟨d, hd, N, τ, F, P, ht, hc, hf, hn, hF, hp, h⟩ :=
    matrixApproximable_normal_ultraproduct_realization Y hy
  let w : System := ⟨fun i j => Y (.inl i) (.inl j),
    { Hilbert := MatrixTraceHilbert d hd (hyperfilter ℕ)
      algebra := N
      trace := τ
      normalized := ht
      cyclic := hc
      faithful := hf
      normal := hn
      finite := mul_star_eq_one_of_faithful_trace τ.toLinearMap.toAddMonoidHom hc hf
      projections := fun i => P (.inl i)
      isProjection := fun _ => hp _
      moments := fun i j => (h (.inl i) (.inl j)).symm }⟩
  refine ⟨w, ⟨d, hd, F, hF⟩, fun k => P (.inr k), fun k => hp _, ?_⟩
  funext i j
  cases i <;> cases j <;> exact h _ _

theorem interaction_eq (z : System) (U : Fin n → z.2.algebra.toStarSubalgebra)
    (hu : ∀ i, IsStarProjection (U i)) :
    core n C t b ℓ (tuple z U) =
      interactionScore z.2.trace (cutBlock C) b (-t 0) (fun k => charge t b ℓ (k.val+1))
        z.2.projections U := by
  have hBB :
      (∑ i : Fin 4, ∑ j : Fin 4, (if i < j then C i.castSucc j.castSucc else 0) *
        (z.2.trace (z.2.projections i * z.2.projections j)).re) =
      ∑ j, ∑ i ∈ Finset.Iio j, cutBlock C i j *
        (z.2.trace (z.2.projections i * z.2.projections j)).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Finset.Iio j = Finset.univ.filter (fun i => i < j) by ext; simp, Finset.sum_filter]
    simp only [ite_mul, zero_mul, cutBlock]
  have hTT (k : Fin n) :
      (∑ j : Fin n, (if j < k then t 0 else 0) * (z.2.trace (U k * U j)).re) =
      t 0 * ∑ j ∈ Finset.Iio k, (z.2.trace (U j * U k)).re := by
    rw [Finset.mul_sum, show Finset.Iio k = Finset.univ.filter (fun j => j < k) by ext; simp,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by rw [ite_mul, zero_mul, z.2.cyclic]
  have hsum (k : Fin n) : (z.2.trace (U k * ∑ i, z.2.projections i)).re =
      ∑ i, (z.2.trace (U k * z.2.projections i)).re := by
    simp only [Finset.mul_sum, map_sum, Complex.re_sum]
  simp only [core, interactionScore, baseScore, auxiliary, tuple, Sum.elim_inl, Sum.elim_inr,
    fun i => (z.2.isProjection i).isIdempotentElem.eq, fun k => (hu k).isIdempotentElem.eq,
    hTT, hsum]
  rw [Finset.sum_add_distrib, hBB, add_comm (∑ i, b i * _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem spectral_of_core (hT : CoreTransfer C t) (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) (hp : t 0 = -a) (L : ℝ)
    (hy : Monotone (grid (n := n) a (b 0) L (t 1 - 2*t 0))) :
    SpectralTransfer n (cutBlock C) b a (grid a (b 0) L (t 1 - 2*t 0)) := by
  intro z
  let c := t 1 - 2*t 0
  let ℓ := a * (1+L)
  let f : Fin n → ℝ := fun k => charge t b ℓ (k.val+1)
  have hlin : f = linear a (b 0) L c := by
    funext k
    simp [f, ℓ, c, charge, linear]
  have hgrid (k : Fin n) : f k - a*k.val = a * grid a (b 0) L c k := by
    rw [hlin, grid_identity ha]
  obtain ⟨U, hu, he⟩ := (multiple_threshold_minimum z.2.algebra z.2.trace z.2.cyclic
    (sumOp z) (sum_nonneg z).isSelfAdjoint ha.le f _ hgrid hy).1
  obtain ⟨Y, hyY, hle⟩ := hT n hn b ℓ _ (realize z U hu)
  obtain ⟨w, hw, V, hv, rfl⟩ := from_approx hyY
  refine ⟨w, hw, ?_⟩
  rw [interaction_eq _ _ _ _ w V hv, interaction_eq _ _ _ _ z U hu, hp, neg_neg] at hle
  change baseScore _ _ _ _ + auxiliary w.2.trace (sumOp w) a f V ≤
    baseScore _ _ _ _ + auxiliary z.2.trace (sumOp z) a f U at hle
  rw [he] at hle
  exact (add_le_add_right (penalty_le_auxiliary w.2.trace w.2.cyclic (sumOp w)
    (sum_nonneg w).isSelfAdjoint ha.le f _ hgrid V hv) _).trans hle

end Positions
end SynchronousBinary.Tsirelson.Threshold
