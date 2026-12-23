import SynchronousBinary.Shared.Hyperfinite.HyperfiniteFactor
import SynchronousBinary.Shared.Traces.FactorCorners

/-! Small finite-stage projections and nonzero corner partial isometries prove diffuseness of the actual tower factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU

theorem small_stage_projection (ε : ℝ) (hε : 0<ε) :
    ∃ E : (towerVonNeumann U hU).toStarSubalgebra,
      IsStarProjection E ∧ E≠0 ∧ (towerTrace U hU E).re<ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let i : Stage n := Classical.choice (stageNonempty n)
  let e : StageMatrix n := Matrix.single i i 1
  have he : IsStarProjection e := by
    constructor
    · change e*e=e
      simp [e,Matrix.single_mul_single_same]
    · change star e=e
      simp [e,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
  let E := intoTower U hU n e
  have hEt : towerTrace U hU E=1/(dims n : ℂ) := by
    rw [intoTower_trace]
    simp [e,stageTrace,dims]
  have hEr : (towerTrace U hU E).re=1/(dims n : ℝ) := by
    rw [hEt]
    simp [Complex.div_natCast_re]
  refine ⟨E,he.map (intoTower U hU n),?_,?_⟩
  · intro hzero
    have h0 : (1 : ℂ)/(dims n)=0 := by rw [← hEt,hzero,map_zero]
    have hd : (dims n : ℂ) ≠ 0 := by exact_mod_cast (dims_pos n).ne'
    exact one_ne_zero ((div_eq_zero_iff.mp h0).resolve_right hd)
  · rw [hEr]
    apply lt_of_le_of_lt _ hn
    apply one_div_le_one_div_of_le (by positivity)
    have h : n+1 ≤ dims n := by rw [dims,stage_card]; exact Nat.self_le_factorial _
    exact_mod_cast h

theorem tower_diffuse : VonNeumannProjection.Diffuse (towerVonNeumann U hU) := by
  intro P hP hP0
  let τ := towerTrace U hU
  have hpnonneg : 0≤τ P := τ.map_nonneg hP.nonneg
  have hpzero : τ P≠0 := by
    intro h
    apply hP0
    apply towerTrace_faithful U hU P
    rw [hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq]
    exact h
  have hp : 0<(τ P).re := by
    apply lt_of_le_of_ne hpnonneg.1
    intro h
    apply hpzero
    exact Complex.ext h.symm hpnonneg.2.symm
  obtain ⟨E,hE,hE0,hEt⟩ := small_stage_projection U hU (τ P).re hp
  obtain ⟨V,hV0,hVi,hVf,hVE,hVP,hV⟩ := VonNeumannFactor.nonzero_corner_partial_isometry
    (towerVonNeumann U hU) (tower_isFactor U hU) P E hP hE hP0 hE0
  refine ⟨V*star V,hVf,hVP,?_,?_⟩
  · intro hzero
    apply hV0
    apply towerTrace_faithful U hU V
    rw [towerTrace_cyclic,hzero,map_zero]
  · intro heq
    have hle : (τ (star V*V)).re≤(τ E).re := (τ.monotone hVE).1
    have hcyc := congrArg Complex.re (towerTrace_cyclic U hU (star V) V)
    rw [heq] at hcyc
    exact (not_le_of_gt hEt) (hcyc ▸ hle)


end SynchronousBinary.HyperfiniteConstruction
