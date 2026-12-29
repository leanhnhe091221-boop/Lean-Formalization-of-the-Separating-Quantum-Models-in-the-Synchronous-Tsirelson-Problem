import SynchronousBinary.Tsirelson.EmbeddingPhysicalTrace
import SynchronousBinary.Tsirelson.CornerPhaseBridge

/-! §12.2. The velocity of finite competitors after joint conjugacy.
A single bound works for δ ≤ κ over all auxiliary dimensions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Rigid Rigid.LinearRepair GlobalCritical
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {n k : ℕ}

theorem curved_velocity (hk : 0 < k) (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ)
    {z κ β U μ δ c : ℝ} (hz : z = κ*U+1/2) (hu : 2 ≤ U) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hκ : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (hδ : δ ≤ κ) (hc : 0 < c)
    (R : Fin 4 → Mat n) (hr : ∀ i, IsStarProjection (R i))
    (hst : Stable n (curvedData z α r ε κ β U μ δ) R c)
    {E : Site n → Site n → CMatrix ((2*n+1)*k)} (hE : Rigid.MatrixUnits E)
    (P : Fin 4 → CMatrix ((2*n+1)*k)) (hp : Projections P)
    (hnear : let q := curvedObjective α r ε κ β U μ δ hκ hd.1
             q.finite P ≤ q.finite (fun i => physicalMatrix (R i)) + (κ*δ)^2) :
    let q := curvedObjective α r ε κ β U μ δ hκ hd.1
    ∃ T : Fin 4 → CMatrix ((2*n+1)*k), Projections T ∧ q.finite T = q.finite P ∧
      dist₁ (matrixTrace _) T (fun i => ampHom hE (R i)) ≤ velocityConstant c * (κ*δ) := by
  intro q
  have hδ' := hd.1
  have hβ : β*δ ≤ 6*κ := (mul_le_mul_of_nonneg_right
    (show β ≤ 6 by linarith only [hb.2]) hδ'.le).trans (by linarith only [hδ])
  have herr : κ*β*δ^3/6 ≤ (κ*δ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hβ (show 0 ≤ κ*δ^2 by positivity)]
  have : NeZero ((2*n+1)*k) := ⟨by positivity⟩
  let τ := matrixTrace ((2*n+1)*k)
  have h1 : τ 1 = 1 := by unfold τ; rw [matrixTrace_eq,normalizedTrace_one]
  have hcyc : ∀ x y, τ (x*y) = τ (y*x) := by
    intro x y
    unfold τ
    rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  refine stable_velocity hk q R hr hc (mul_pos hκ hd.1) hst ?_
    (clippedWave U μ β κ δ) (clippedWave_lipschitz hm hb hκ hd)
    (a := curvedConstant z κ β U μ δ) ?_ hE P hp hnear
  · exact fun x hx => (SmoothTrace.perturbation_derivative hm hb _ _ hx).continuousAt.continuousWithinAt
  · exact fun T hT => (curved_bridge τ hcyc h1 α r ε hz hu hm hb hκ hd T hT).trans herr

/-- The O(t) estimate controls the velocity of the sum and all four
individual velocities, even when their operator norms diverge. -/
theorem near_velocity {d : ℕ} (T R : Fin 4 → CMatrix d) (hT : Projections T)
    (hR : Projections R) {t C : ℝ} (ht : 0 < t)
    (h : dist₁ (matrixTrace d) T R ≤ C*t) :
    ∃ W : Fin 4 → CMatrix d, (∀ i, IsSelfAdjoint (W i)) ∧
      (∀ i, T i = R i + t • W i) ∧ (∀ i, hsNorm (W i) ≤ C) ∧
      IsSelfAdjoint (∑ i, W i) ∧ hsNorm (∑ i, W i) ≤ C ∧
      (∑ i, T i) = (∑ i, R i) + t • ∑ i, W i := by
  let W := fun i => t⁻¹ • (T i - R i)
  have hw (i) : IsSelfAdjoint (W i) :=
    (IsSelfAdjoint.all _).smul ((hT i).isSelfAdjoint.sub (hR i).isSelfAdjoint)
  have he (i) : T i = R i + t • W i := by
    unfold W
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    abel
  have hb : ∑ i, hsNorm (W i) ≤ C := by
    unfold W
    simp only [← Complex.coe_smul,hsNorm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht),← Finset.mul_sum]
    rw [inv_mul_le_iff₀ ht,mul_comm]
    simpa only [dist₁,two,matrixTrace_norm] using h
  refine ⟨W,hw,he,fun i => (Finset.single_le_sum (f := fun j => hsNorm (W j))
    (fun _ _ => hsNorm_nonneg _) (Finset.mem_univ i)).trans hb,?_,?_,?_⟩
  · simp only [IsSelfAdjoint,star_sum,fun i => (hw i).star_eq]
  · refine le_trans ?_ hb
    simpa only [two,matrixTrace_norm] using GlobalCritical.two_sum (matrixTrace d) W
  · rw [Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i

end SynchronousBinary.Tsirelson.Response
