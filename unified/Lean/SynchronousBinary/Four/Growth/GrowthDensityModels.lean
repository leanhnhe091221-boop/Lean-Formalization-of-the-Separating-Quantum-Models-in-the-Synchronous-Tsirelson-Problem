import SynchronousBinary.Four.Growth.GrowthEuclideanModels
import SynchronousBinary.Eight.Kernels.WeightedDensityBounds

/-! Almost central positive matrix densities with the prescribed tracial moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology QuantumMatrices MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_almost_central_density_model
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
      (M : Fin N → CMatrix m) (D : J → CMatrix m),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ i, IsStarProjection (M i)) ∧
      (∀ k, 0 ≤ D k) ∧ (∀ k, rectHSNorm 1 (D k) = 1) ∧
      (∀ k, (D k*D k).trace = 1) ∧
      (∀ (i j : Option (Fin N)),
        |(∑ k, w k*(Option.elim' 1 M i*Option.elim' 1 M j*(D k*D k)).trace.re) -
          (τ (Option.elim' 1 P i*Option.elim' 1 P j)).re| < ε+2*Real.sqrt ε) ∧
      ∀ i, ∑ k, w k*rectHSNorm 1 (M i*D k-D k*M i)^2 < 8*ε := by
  obtain ⟨n,m,hn,hm,J,hJ,w,Q,R,η,hw,hw1,hη,hQ,hR,he,hs⟩ :=
    exists_nearly_synchronous_euclidean_trace_model τ hτ htr hfaith P hP hg ε hε
  refine ⟨m,hm,J,hJ,w,fun i => localMatrix (R i),fun k => densityRoot (η k),hw,hw1,
    fun i => localMatrix_isStarProjection _ (hR i),fun k => densityRoot_nonneg _,
    fun k => (densityRoot_norm _).trans (hη k),?_,?_,?_⟩
  · intro k
    rw [densityRoot_sq,reducedDensity_trace,hη k]
    norm_num
  · intro i j
    have hqa : IsStarProjection (Option.elim' 1 Q i) := by
      cases i with | none => exact .one _ | some i => exact hQ i
    have hra : IsStarProjection (Option.elim' 1 R i) := by
      cases i with | none => exact .one _ | some i => exact hR i
    have hrb : IsStarProjection (Option.elim' 1 R j) := by
      cases j with | none => exact .one _ | some j => exact hR j
    have hsa : ∑ k, w k*‖TensorProduct.mapL (Option.elim' 1 Q i) 1 (η k)-
        TensorProduct.mapL 1 (Option.elim' 1 R i) (η k)‖^2 < 4*ε := by
      cases i with
      | none => simpa using (mul_pos (by norm_num : (0:ℝ)<4) hε)
      | some i => exact hs i
    have hb := weighted_density_pair_moment_error_lt w hw hw1 η hη
      (Option.elim' 1 Q i) (Option.elim' 1 R i) (Option.elim' 1 R j) hqa hra hrb ε hε hsa
    have hmi : localMatrix (Option.elim' 1 R i) = Option.elim' 1 (fun a => localMatrix (R a)) i := by
      cases i <;> simp only [Option.elim'_none,Option.elim'_some,localMatrix_one]
    have hmj : localMatrix (Option.elim' 1 R j) = Option.elim' 1 (fun a => localMatrix (R a)) j := by
      cases j <;> simp only [Option.elim'_none,Option.elim'_some,localMatrix_one]
    rw [hmi,hmj] at hb
    have ht := abs_sub_le
      (∑ k, w k*(Option.elim' 1 (fun a => localMatrix (R a)) i*
        Option.elim' 1 (fun a => localMatrix (R a)) j*(densityRoot (η k)*densityRoot (η k))).trace.re)
      (∑ k, w k*(inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 R j) (η k)) (η k)).re)
      (τ (Option.elim' 1 P i*Option.elim' 1 P j)).re
    linarith [he i j]
  · intro i
    exact weighted_density_commutator_sq_lt w hw η (Q i) (R i) (hQ i) (hR i) ε (hs i)

end SynchronousBinary.GrowthAnalysis
