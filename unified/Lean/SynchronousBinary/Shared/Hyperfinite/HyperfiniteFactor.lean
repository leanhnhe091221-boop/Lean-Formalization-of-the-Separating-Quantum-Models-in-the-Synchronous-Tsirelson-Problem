import SynchronousBinary.Shared.Hyperfinite.HyperfiniteVonNeumann
import SynchronousBinary.Shared.Analysis.FullMatrixTraceUniqueness
import SynchronousBinary.Definitions.Factor

/-! Finite-matrix trace uniqueness and vector approximation prove that the concrete tower algebra has scalar center. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU

theorem tower_central_stage_pairing (z : (towerVonNeumann U hU).toStarSubalgebra)
    (hz : ∀ a, Commute z a) (n : ℕ) (a : StageMatrix n) :
    towerTrace U hU (z*intoTower U hU n a)=towerTrace U hU z*stageTrace a := by
  let π := intoTower U hU n
  let τ := towerTrace U hU
  let φ : StageMatrix n →ₗ[ℂ] ℂ := {
    toFun := fun a => τ (z*π a)
    map_add' := by intro a b; simp [mul_add,map_add]
    map_smul' := by intro c a; simp [mul_smul_comm,map_smul] }
  have hφ (a b : StageMatrix n) : φ (a*b)=φ (b*a) := by
    change τ (z*π (a*b))=τ (z*π (b*a))
    rw [map_mul π,map_mul π]
    calc
      τ (z*(π a*π b))=τ ((z*π a)*π b) := by rw [mul_assoc]
      _=τ (π b*(z*π a)) := towerTrace_cyclic U hU _ _
      _=τ ((π b*z)*π a) := by rw [mul_assoc]
      _=τ ((z*π b)*π a) := by rw [← (hz (π b)).eq]
      _=τ (z*(π b*π a)) := by rw [mul_assoc]
  have h := cyclic_linear_matrix_trace φ hφ a
  change τ (z*π a)=τ (z*π 1)*(Matrix.trace a/Fintype.card (Stage n)) at h
  simpa only [map_one,mul_one,stageTrace] using h

theorem tower_isFactor : VonNeumannFactor.IsFactor (towerVonNeumann U hU) := by
  intro z hz
  let τ := towerTrace U hU
  let w := z-τ z • 1
  let ξ := matrixHilbertEmbedding dims dims_pos U 1
  have hwc (a : (towerVonNeumann U hU).toStarSubalgebra) : Commute w a := by
    change (z-τ z • 1)*a=a*(z-τ z • 1)
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    rw [(hz a).eq]
  have hwt : τ w=0 := by
    simp [w,τ,map_sub,map_smul,towerTrace_one,smul_eq_mul]
  have horth (n : ℕ) (a : StageMatrix n) :
      inner ℂ ((intoTower U hU n a).val ξ) (w.val ξ)=0 := by
    have h := tower_central_stage_pairing U hU w hwc n (star a)
    rw [hwt,zero_mul,map_star,towerTrace_cyclic] at h
    change inner ℂ ξ ((intoTower U hU n a).val.adjoint (w.val ξ))=0 at h
    rwa [ContinuousLinearMap.adjoint_inner_right] at h
  have hn : ‖w.val ξ‖=0 := by
    by_contra hn
    have hp : 0<‖w.val ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    obtain ⟨n,a,ha⟩ := finiteStage_strong_approximation U hU w ξ (‖w.val ξ‖/2) (by positivity)
    have hi : inner ℂ (w.val ξ-(intoTower U hU n a).val ξ) (w.val ξ)=inner ℂ (w.val ξ) (w.val ξ) := by
      rw [inner_sub_left,horth,sub_zero]
    have hb := norm_inner_le_norm (𝕜 := ℂ) (w.val ξ-(intoTower U hU n a).val ξ) (w.val ξ)
    rw [hi] at hb
    have hs : ‖inner ℂ (w.val ξ) (w.val ξ)‖=‖w.val ξ‖^2 := by simp [inner_self_eq_norm_sq_to_K]
    rw [hs,norm_sub_rev] at hb
    nlinarith
  have hv : w.val ξ=0 := norm_eq_zero.mp hn
  have hw : w=0 := towerTrace_faithful U hU w (by
    change VonNeumannProjection.vectorTrace (towerVonNeumann U hU) ξ (star w*w)=0
    rw [VonNeumannProjection.vectorTrace_star_mul,hv,inner_zero_left])
  exact ⟨τ z,sub_eq_zero.mp hw⟩


end SynchronousBinary.HyperfiniteConstruction
