import SynchronousBinary.Tsirelson.RigidEigenAnalytic
import SynchronousBinary.Tsirelson.RigidEigenLift
import SynchronousBinary.Tsirelson.AppendixAWeights

/-! §9.3. The prescribed characteristic-root chart with its physical
orthonormal eigenvectors. Both branches have the diagonal labels at zero. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Filter Topology AppendixA SynchronousBinary.Tsirelson.Word
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {p : Weights n}

theorem GoodWeights.rotation_for_roots (hp : GoodWeights p)
    (had : ∀ᶠ y in 𝓝 (diagPoint p), AdmissibleAt n y)
    (r : GapVector → Site n → ℝ) (hr : ContinuousAt r (diagPoint p))
    (he : r (diagPoint p) = diagRoots p)
    (hc : ∀ᶠ y in 𝓝 (diagPoint p), RootList n y (r y)) :
    ∃ U : GapVector → Mat n, U (diagPoint p) = 1 ∧ AnalyticAt ℝ U (diagPoint p) ∧
      ∀ᶠ y in 𝓝 (diagPoint p), (U y)ᵀ * U y = 1 ∧
        (physicalWeights n y).field (y 3) (y 4) (y 5) (y 6) (y 7) * U y =
          U y * diagonal (r y) := by
  let K : GapVector → Mat n := fun y => physicalK (physicalWeights n y) (pad8 y)
  have hm : ∀ᶠ y in 𝓝 (diagPoint p), Matches (physicalWeights n y) (pad8 y) :=
    had.mono fun _ hy => hy.match_weights
  have han (i j) : AnalyticAt ℝ (fun y => K y i j) (diagPoint p) :=
    (weight_analytic hm).field i j
  have hs (y) : (K y).IsSymm := isHermitian_iff_isSymm.mp (physicalK_hermitian _ _)
  have h₀ : K (diagPoint p) = diagonal (r (diagPoint p)) := by
    unfold K
    rw [physicalWeights_diag hp,← Weights.field_appendix,he]
    exact p.field_diagonal
  have hi : Function.Injective (r (diagPoint p)) := by
    rw [he]
    exact p.diag_inj hp.small.le
  have hc' : ∀ᶠ y in 𝓝 (diagPoint p), ∀ i, (K y).charpoly.eval (r y i) = 0 := by
    filter_upwards [hm,hc] with y hy h i
    unfold K
    rw [← hy.charpoly]
    exact h i
  obtain ⟨U,hu,ha,h⟩ := orthogonal_rotation han hs h₀ hi hr hc'
  refine ⟨U,hu,ha,?_⟩
  filter_upwards [h] with y hy
  refine ⟨hy.1,?_⟩
  rw [←hy.2]
  exact congrArg (fun M : Mat n => M * U y)
    ((physicalWeights n y).field_appendix (pad8 y))

theorem GoodWeights.diag_rotation (hp : GoodWeights p)
    (had : ∀ᶠ y in 𝓝 (diagPoint p), AdmissibleAt n y) :
    ∃ (r : GapVector → Site n → ℝ) (U : GapVector → Mat n),
      AnalyticAt ℝ r (diagPoint p) ∧ r (diagPoint p) = diagRoots p ∧
      (∀ᶠ y in 𝓝 (diagPoint p), RootList n y (r y)) ∧ U (diagPoint p) = 1 ∧
      AnalyticAt ℝ U (diagPoint p) ∧ ∀ᶠ y in 𝓝 (diagPoint p), (U y)ᵀ * U y = 1 ∧
        (physicalWeights n y).field (y 3) (y 4) (y 5) (y 6) (y 7) * U y =
          U y * diagonal (r y) := by
  obtain ⟨r,hr,he,_,hc⟩ := hp.diag_branch
  obtain ⟨U,hu,ha,h⟩ := hp.rotation_for_roots had r hr.continuousAt he hc
  exact ⟨r,U,hr,he,hc,hu,ha,h⟩

end SynchronousBinary.Tsirelson.Rigid
