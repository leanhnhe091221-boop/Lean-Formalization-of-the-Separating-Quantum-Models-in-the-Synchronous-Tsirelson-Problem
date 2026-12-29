import SynchronousBinary.Tsirelson.RigidEigenAnalytic
import SynchronousBinary.Tsirelson.RigidEigenLift

/-! §9.3. Local analytic eigenvectors at the equal-weight field.
Working directly with the physical field avoids any requirement that the two
weights of the last pair be distinct at the base point. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Filter Topology AppendixA SynchronousBinary.Tsirelson.Word
open scoped Matrix.Norms.L2Operator

theorem center_rotation {n : ℕ} (w : GapVector → Weights n)
    (hw : WeightAnalytic w center) (ha : (w center).a < 3) :
    ∃ (r : GapVector → Site n → ℝ) (U : GapVector → Mat n),
      AnalyticAt ℝ r center ∧ r center = diagRoots (w center) ∧ U center = 1 ∧
      AnalyticAt ℝ U center ∧ ∀ᶠ y in 𝓝 center, (U y)ᵀ * U y = 1 ∧
        (w y).field (y 3) (y 4) (y 5) (y 6) (y 7) * U y = U y * diagonal (r y) ∧
        ∀ i, ((w y).field (y 3) (y 4) (y 5) (y 6) (y 7)).charpoly.eval (r y i) = 0 := by
  let K : GapVector → Mat n := fun y => physicalK (w y) (pad8 y)
  have hk (y : GapVector) : (w y).field (y 3) (y 4) (y 5) (y 6) (y 7) = K y :=
    (w y).field_appendix (pad8 y)
  have han (i j) : AnalyticAt ℝ (fun y => K y i j) center := hw.field i j
  have hs (y) : (K y).IsSymm := isHermitian_iff_isSymm.mp (physicalK_hermitian _ _)
  have h₀ : K center = diagonal (diagRoots (w center)) := by
    rw [← hk]
    exact (w center).field_diagonal
  have hi : Function.Injective (diagRoots (w center)) := (w center).diag_inj ha.le
  obtain ⟨r,hr₀,hr,hc⟩ := analytic_roots (A := K) han
    (by rw [h₀, Matrix.charpoly_diagonal]) hi
  obtain ⟨U,hu,huan,h⟩ := orthogonal_rotation (K := K) (r := r) han hs
    (by rw [hr₀,h₀]) (hr₀.symm ▸ hi) hr.continuousAt hc
  refine ⟨r,U,hr,hr₀,hu,huan,?_⟩
  filter_upwards [h,hc] with y hy hy'
  rw [hk]
  exact ⟨hy.1,hy.2,hy'⟩

end SynchronousBinary.Tsirelson.Rigid
