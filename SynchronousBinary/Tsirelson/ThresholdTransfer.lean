import SynchronousBinary.Tsirelson.ThresholdTranslate
import SynchronousBinary.Tsirelson.ThresholdTargets
import SynchronousBinary.Tsirelson.ThresholdShape

/-! Proposition 11.2 and Lemma 11.3 from the physical input, with actual matrix-limit competitors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Asymptotics Band
open scoped ComplexOrder

open scoped Topology CStarAlgebra

/-- Equation (11.1), for arbitrary entries A, B, D of a real symmetric
two-by-two matrix and six positive sites. -/
theorem proposition_11_2 (phys : Physical.PhysicalInput) {n : ℕ} (hn : 1 ≤ n)
    (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a c L : ℝ)
    (hC : ∀ i j, C i j = Physical.parabola A B D (x i) (x j) - Physical.parabola A B D g d)
    (hp : Physical.parabola A B D (x 0) d - Physical.parabola A B D g d = -a)
    (hc : Physical.parabola A B D (x 1) d - Physical.parabola A B D g d - 2*(-a) = c)
    (ha : 0 < a) (hy : Monotone (grid (n := n) a (b 0) L c)) :
    SpectralTransfer n C b a (grid a (b 0) L c) := by
  let R := Physical.parabolic A B D (Physical.coordinates x g d)
  have hT : Physical.Good R :=
    phys.translated rfl (Physical.coordinates_positive hx hg hd) A B D
  obtain ⟨eC, et⟩ := Physical.parameters A B D x g d
  have he : Positions.cutBlock (Physical.C R) = C :=
    funext fun i => funext fun j => (eC i j).trans (hC i j).symm
  have ht₀ : Physical.t R 0 = -a := (et 0).trans hp
  have ht₁ : Physical.t R 1 - 2 * Physical.t R 0 = c := by
    rw [ht₀]
    exact (congrArg (fun z => z - 2*(-a)) (et 1)).trans hc
  have hgrid : Monotone (grid (n := n) a (b 0) L (Physical.t R 1 - 2 * Physical.t R 0)) :=
    ht₁.symm ▸ hy
  have h := Positions.spectral_of_core (Physical.C R) (Physical.t R) b hT hn ha ht₀ L hgrid
  rwa [he, ht₁] at h

theorem spectral_realized (phys : Physical.PhysicalInput)
    (α w : ℝ) (n : ℕ) (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a c L ε : ℝ)
    (hn : 1 ≤ n) (ha : 0 < a) (h : realizes α w ε a c C)
    (hy : Monotone (grid (n := n) a (b 0) L c)) :
    SpectralTransfer n C b a (grid a (b 0) L c) := by
  obtain ⟨x, g, d, hx, hg, hd, hC, hp, hc⟩ := h
  have he (u v : ℝ) : Physical.parabola (ε*(α+w^2)) (ε*(-w)) ε u v = form ε α w u v := by
    unfold Physical.parabola Physical.W form
    ring
  refine proposition_11_2 phys hn (ε*(α+w^2)) (ε*(-w)) ε x g d hx hg hd C b a c L
    ?_ ?_ ?_ ha hy
  · simpa only [he] using hC
  · simpa only [he] using hp
  · simpa only [he] using hc

/-- Equation (11.5) with the actual normal tracial source and a matrix tracial
ultraproduct target. The coefficients have the expansion in
`coeff_epsilon_expansion` and their values at zero satisfy `coeff_fixed`. -/
theorem lemma_11_3 (phys : Physical.PhysicalInput) (α : ℝ) {r : Fin 4 → ℝ}
    (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1)
    {κ β U : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hb' : β ≤ 1/32) (hu : 2 ≤ U) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransfer ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1))
          (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) :=
  curved_transfer α hp hr hk hb hb' hu μ SpectralTransfer
    (spectral_realized phys α (r 0 + r 1))

theorem threshold_score_eq (z : System) {n : ℕ} (C : Moments (Fin 4)) (a u : ℝ)
    (y : Fin n → ℝ) :
    thresholdScore z.2.trace C (fun _ => a * (u - 1)) a y z.2.projections =
      (∑ j, ∑ i ∈ Finset.Iio j, C i j * z.1 i j) +
        a * (u - 1) * (z.2.trace (sumOp z)).re -
        a * ∑ k, (z.2.trace (sumOp z - y k • (1 : z.2.algebra.toStarSubalgebra))⁺).re := by
  unfold thresholdScore baseScore penalty sumOp
  simp only [z.2.moments, map_sum, Complex.re_sum, ← Finset.mul_sum, neg_mul, sub_eq_add_neg]

end SynchronousBinary.Tsirelson.Threshold
