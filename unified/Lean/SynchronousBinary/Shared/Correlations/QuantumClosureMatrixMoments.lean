import SynchronousBinary.Shared.Correlations.QuantumDensityObjective
import SynchronousBinary.Matrix.Spectral.MatrixMomentConvexity
import Mathlib.Analysis.LocallyConvex.Separation

/-! Every synchronous quantum limit has approximable normalized matrix projection moments. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open MatrixAnalysis CommutingStrategy Filter Topology
variable {ι : Type*} [Fintype ι]

lemma finite_moment_functional (f : Moments ι →L[ℝ] ℝ) :
    ∃ c : ι → ι → ℝ, ∀ m : Moments ι, f m=momentObjective c m := by
  classical
  let E (i j : ι) : Moments ι := Pi.single i (Pi.single j 1)
  refine ⟨fun i j => f (E i j),fun m => ?_⟩
  have hm : m=∑ i, ∑ j, m i j • E i j := by
    ext i j
    simp only [E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [ite_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hm]
  simp only [map_sum,map_smul,smul_eq_mul,momentObjective,mul_comm]

lemma quantum_closure_objective_error_le (c : ι → ι → ℝ) (r : ℝ)
    (hr : ∀ m : Moments ι, MatrixRealizable m → momentObjective c m ≤ r)
    {p : Table ι} (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (t : ℝ) (ht : 0<t) :
    momentObjective c (tableMoments p) ≤
      r+coefficientMass c*(totalSynchronyError p+t+Real.sqrt 2*totalSynchronyError p/t) := by
  have hclosed : IsClosed {q : Table ι | momentObjective c (tableMoments q) ≤
      r+coefficientMass c*(totalSynchronyError q+t+Real.sqrt 2*totalSynchronyError q/t)} := by
    apply isClosed_le
    · unfold momentObjective tableMoments
      fun_prop
    · unfold totalSynchronyError synchronyError
      fun_prop
  exact closure_minimal (fun _ hq => finiteTensor_objective_le c r hr hq t ht) hclosed hp

theorem quantum_closure_objective_le (c : ι → ι → ℝ) (r : ℝ)
    (hr : ∀ m : Moments ι, MatrixRealizable m → momentObjective c m ≤ r)
    {p : Table ι} (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) : momentObjective c (tableMoments p) ≤ r := by
  have hz : totalSynchronyError p=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [synchronyError,hs i true false (by decide),hs i false true (by decide)]
  have hb (t : ℝ) (ht : 0<t) : momentObjective c (tableMoments p) ≤ r+coefficientMass c*t := by
    have h := quantum_closure_objective_error_le c r hr hp t ht
    simpa [hz] using h
  have hf : Continuous (fun t : ℝ => r+coefficientMass c*t) := by fun_prop
  have h := ge_of_tendsto' ((hf.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (fun n : ℕ => hb (1/((n:ℝ)+1)) (by positivity))
  simpa using h

theorem quantum_closure_matrixApproximable {p : Table ι}
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) : MatrixApproximable (tableMoments p) := by
  by_contra hn
  obtain ⟨f,r,hr,hsep⟩ := geometric_hahn_banach_closed_point
    (matrixApproximable_convex (ι := ι)) matrixApproximable_isClosed hn
  obtain ⟨c,hc⟩ := finite_moment_functional f
  have hb : ∀ m : Moments ι, MatrixRealizable m → momentObjective c m ≤ r := by
    intro m hm
    rw [←hc]
    exact (hr m (matrixRealizable_approximable m hm)).le
  have h := quantum_closure_objective_le c r hb hp hs
  rw [←hc] at h
  exact (not_lt_of_ge h) hsep

end SynchronousBinary.QuantumCorrelations
