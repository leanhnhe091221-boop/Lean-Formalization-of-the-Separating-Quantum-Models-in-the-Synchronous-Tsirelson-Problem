import SynchronousBinary.Tsirelson.EmbeddingUniform
import SynchronousBinary.Tsirelson.ResponseLiftComparison

/-! §12.3. Apply the restricted transfer to the tracial trial in the
physical amplification. The analytic estimates only have to hold along
arbitrarily small choices of δ for each fixed κ and phase parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Filter Topology Restricted Rigid.LinearRepair
open Phys (V response)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d : ℕ}

def curvedObjective (α : ℝ) (r : Fin 4 → ℝ) (ε κ β U μ δ : ℝ)
    (hk : 0 < κ) (hδ : 0 < δ) : Objective where
  n := ⌊(U+6)/δ⌋₊
  C := Threshold.coeff α r κ β (Threshold.scale r ε) δ
  b := fun _ => κ*δ*(Threshold.curve U μ β 0 - 1)
  a := κ*δ
  y := fun k => Threshold.curve U μ β ((k.val+1:ℝ)*δ)
  nonneg := (mul_pos hk hδ).le

/-- A pair of physical estimates with error bounded by η. Includes
the moving response, which need only approximate the target. -/
structure Estimates (X : Space.{0}) (hd : 0 < d) (Q : Fin d → X.Alg)
    (l : Fin d → ℝ) (target : Data d) (obj : Objective) (t η : ℝ) where
  H : V d →L[ℝ] V d
  g : Fin d → V d
  unit : IsUnit H
  zero : ∑ i, g i = 0
  close : dist (response H g) target ≤ η
  R : Fin 4 → CMatrix d
  hr : ∀ i, IsStarProjection (R i)
  P : Fin 4 → (X.amp d hd).Alg
  hp : ∀ i, IsStarProjection (P i)
  anchor : ℝ
  window : ℝ
  width : 0 < window
  trial : Lift.UpperEstimate H g X.tr Q l
    (d * (Threshold.thresholdScore (X.amp d hd).tr obj.C obj.b obj.a obj.y P - anchor) / t^2) η
  matrix : ∀ k : ℕ, 0 < k → ∀ T : Fin 4 → CMatrix (d*k), (∀ i, IsStarProjection (T i)) →
    obj.finite T ≤ obj.finite R + window →
    ∃ Q' : Fin d → CMatrix k, (∀ i, IsStarProjection (Q' i)) ∧
      Lift.LowerEstimate H g (matrixTrace k) Q' l (d * (obj.finite T - anchor) / t^2) η

def Moving (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) (hd : 0 < d) (target : Data d) : Prop :=
  ∀ (X : Space.{0}) (Q : Fin d → X.Alg), (∀ i, IsStarProjection (Q i)) →
    ∀ l : Fin d → ℝ, ∀ η : ℝ, 0 < η →
      ∃ (κ β U μ : ℝ) (hk : 0 < κ), 0 ≤ β ∧ β ≤ 1/32 ∧ 2 ≤ U ∧
        ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ hδ : 0 < δ,
          Nonempty (Estimates X hd Q l target (curvedObjective α r ε κ β U μ δ hk hδ) (κ*δ) η)

theorem Estimates.comparison_affine {X : Space.{0}} {hd : 0 < d} {Q : Fin d → X.Alg}
    {l : Fin d → ℝ} {target : Data d} {obj : Objective} {t η : ℝ}
    (s : Estimates X hd Q l target obj t η)
    (hfac : VonNeumannFactor.IsFactor X.M) (hf : ∀ x, X.tr (star x * x) = 0 → x = 0)
    (hn : VonNeumannProjection.NormalOnPositive X.M X.tr) (ha : Five.Ready X)
    (hq : ∀ i, IsStarProjection (Q i)) (ht : 0 < t)
    (hc : Threshold.SpectralTransferFive obj.n obj.C obj.b obj.a obj.y) :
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
  have hcomp : obj.Compared z := hc z (X.amp_factor d hd hfac) (ha.amp d hd)
  exact ⟨response s.H s.g,s.close,⟨Comparison.ofLift s.H s.g X.tr Q l hd s.unit s.zero
    X.one hq obj z hcomp s.R s.hr s.anchor t s.window η ht s.width s.trial s.matrix⟩⟩

theorem Estimates.comparison {X : Space.{0}} {hd : 0 < d} {Q : Fin d → X.Alg}
    {l : Fin d → ℝ} {target : Data d} {obj : Objective} {t η : ℝ}
    (s : Estimates X hd Q l target obj t η)
    (hfac : VonNeumannFactor.IsFactor X.M) (hf : ∀ x, X.tr (star x * x) = 0 → x = 0)
    (hn : VonNeumannProjection.NormalOnPositive X.M X.tr) (ha : AmplificationTest X.tr 5)
    (hq : ∀ i, IsStarProjection (Q i)) (ht : 0 < t)
    (hc : Threshold.SpectralTransferFive obj.n obj.C obj.b obj.a obj.y) :
    ∃ M : Data d, dist M target ≤ η ∧ Nonempty (Comparison l M (Lift.moment X.tr Q) η) :=
  s.comparison_affine hfac hf hn (.inl ha) hq ht hc

/-- Restricted comparison at a fixed positive ε. The selection of δ
is made after ε, κ and the phase parameter have all been fixed. -/
theorem comparedAt_five (phys : Threshold.Physical.PhysicalInputFive)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {d : ℕ} (hd : 0 < d) (target : Data d),
      Moving α r ε hd target → ∀ (l : Fin d → ℝ) (m : Data d), Model m → ComparedAt target l m := by
  filter_upwards [Threshold.uniform_five phys α hp hr] with ε hε
  intro d hd target h l m hsrc
  obtain ⟨v,hfac,htest⟩ := hsrc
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
    exact s.comparison_affine hfac v.faithful v.normal htest v.isProjection (mul_pos hk hδ) hδ'
  let e (n : ℕ) := 1 / (n + 1 : ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M hM hs using fun n => step (e n) (by unfold e; positivity)
  refine ⟨M,e,?_,he,hs⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hM he)

theorem transfers_five (phys : Threshold.Physical.PhysicalInputFive)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {d : ℕ} (hd : 0 < d) (target : Data d),
      Moving α r ε hd target → Restricted.Transfers target := by
  filter_upwards [comparedAt_five phys α hp hr] with ε hε
  intro d hd target h
  exact restricted_of_comparisons hd (hε hd target h)

end SynchronousBinary.Tsirelson.Response
