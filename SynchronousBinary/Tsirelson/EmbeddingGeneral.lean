import SynchronousBinary.Tsirelson.EmbeddingExperiment
import SynchronousBinary.Tsirelson.ThresholdTransfer

/-! Unrestricted version of §12.2–3. Both versions use the same
physical estimates. Only the allowed source of (11.5) changes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Topology

theorem uniform_transfer (phys : Physical.PhysicalInput) (α : ℝ) {r : Fin 4 → ℝ}
    (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {κ β U : ℝ}, 0 < κ → 0 ≤ β → β ≤ 1/32 → 2 ≤ U →
    ∀ μ : ℝ, (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransfer ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1)) (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) := by
  filter_upwards [(scale_tendsto hp).eventually (uniform_coefficients α hp hr)] with ε h
  intro κ β U hk hb hb' hu μ
  have hε := h κ β
  refine ⟨hε.1, ?_⟩
  filter_upwards [hε.2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (gt_mem_nhds (show 0 < U+6 by linarith)).filter_mono nhdsWithin_le_nhds] with δ hc hd hd'
  change 0 < δ at hd
  let n := ⌊(U+6)/δ⌋₊
  have hn : (1:ℕ) ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hd, one_mul]; exact hd'.le)
  have hn' : (n:ℝ)*δ ≤ U+6 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have ha := mul_pos hk hd
  have he := spectral_realized phys α (r 0 + r 1) n _ (fun _ => κ*δ*(curve U μ β 0 - 1)) _ _ _ _ hn ha hc
    (grid_monotone ha hb hb' hd hn')
  rw [show grid (n := n) (κ*δ) (κ*δ*(curve U μ β 0-1)) (curve U μ β δ - curve U μ β 0)
    (-2*(κ*δ)*β*δ^2) = (fun k => curve U μ β ((k.val+1:ℝ)*δ)) from
      funext (curve_grid ha U μ β δ)] at he
  exact he

end SynchronousBinary.Tsirelson.Threshold

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Filter Topology Restricted Rigid.LinearRepair
open Phys (V response)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d : ℕ}

theorem Estimates.unrestricted {X : Space.{0}} {hd : 0 < d} {Q : Fin d → X.Alg}
    {l : Fin d → ℝ} {target : Data d} {obj : Objective} {t η : ℝ}
    (s : Estimates X hd Q l target obj t η)
    (hf : ∀ x, X.tr (star x * x) = 0 → x = 0)
    (hn : VonNeumannProjection.NormalOnPositive X.M X.tr)
    (hq : ∀ i, IsStarProjection (Q i)) (ht : 0 < t)
    (hc : Threshold.SpectralTransfer obj.n obj.C obj.b obj.a obj.y) :
    ∃ M : Data d, dist M target ≤ η ∧ Nonempty (Comparison l M (Lift.moment X.tr Q) η) := by
  let Y := X.amp d hd
  let z : Band.System := ⟨fun i j => (Y.tr (s.P i * s.P j)).re,{
    Hilbert := Y.H
    algebra := Y.M
    trace := Y.tr
    normalized := Y.one
    cyclic := Y.cyc
    faithful := X.amp_faithful d hd hf
    normal := X.amp_normal d hd hn
    finite := mul_star_eq_one_of_faithful_trace Y.tr.toLinearMap.toAddMonoidHom Y.cyc
      (X.amp_faithful d hd hf)
    projections := s.P
    isProjection := s.hp
    moments := fun _ _ => rfl
  }⟩
  have hcomp : obj.Compared z := hc z
  exact ⟨response s.H s.g,s.close,⟨Comparison.ofLift s.H s.g X.tr Q l hd s.unit s.zero
    X.one hq obj z hcomp s.R s.hr s.anchor t s.window η ht s.width s.trial s.matrix⟩⟩

/-- Comparison at a fixed positive ε. The selection of δ
is made after ε, κ and the phase parameter have all been fixed. -/
theorem comparedAt_general (phys : Threshold.Physical.PhysicalInput)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {d : ℕ} (hd : 0 < d) (target : Data d),
      Moving α r ε hd target → ∀ (l : Fin d → ℝ) (m : Data d), m ∈ D d → ComparedAt target l m := by
  filter_upwards [Threshold.uniform_transfer phys α hp hr] with ε hε
  intro d hd target h l m hsrc
  obtain ⟨v⟩ := hsrc
  let X : Space.{0} := {
    H := v.Hilbert
    M := v.algebra
    tr := v.trace
    one := v.normalized
    cyc := v.cyclic
  }
  have step (η : ℝ) (hη : 0 < η) :
      ∃ M : Data d, dist M target ≤ η ∧ Nonempty (Comparison l M m η) := by
    obtain ⟨κ,β,U,μ,hk,hb,hb',hu,hfreq⟩ := h X v.projections v.isProjection l η hη
    obtain ⟨δ,⟨hδ,⟨s⟩⟩,hδ'⟩ := (hfreq.and_eventually (hε hk hb hb' hu μ).2).exists
    have hm : Lift.moment X.tr v.projections = m :=
      funext fun i => funext fun j => (v.moments i j).symm
    rw [← hm]
    exact s.unrestricted v.faithful v.normal v.isProjection (mul_pos hk hδ) hδ'
  let e (n : ℕ) := 1 / (n + 1 : ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M hM hs using fun n => step (e n) (by unfold e; positivity)
  refine ⟨M,e,?_,he,hs⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hM he)

theorem transfers_general (phys : Threshold.Physical.PhysicalInput)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {d : ℕ} (hd : 0 < d) (target : Data d),
      Moving α r ε hd target → Transfers target := by
  filter_upwards [comparedAt_general phys α hp hr] with ε hε
  intro d hd target h
  exact transfers_of_comparisons hd (hε hd target h)

end SynchronousBinary.Tsirelson.Response
