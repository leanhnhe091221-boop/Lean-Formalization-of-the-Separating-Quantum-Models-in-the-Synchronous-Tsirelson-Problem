import SynchronousBinary.Shared.Correlations.FiniteDensityModelDefinitions
import SynchronousBinary.Shared.Correlations.QuantumClosureSynchronousApproximation

/-! Exact synchrony gives an exactly central reduced density, without any limiting argument. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis QuantumMatrices MatrixAnalysis CommutingStrategy
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*}

theorem finiteTensor_density_realizable {p : Table ι} (hp : FiniteTensorRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) : FiniteDensityRealizable p := by
  have hrec := quantum_closure_reconstruction (subset_closure hp) hs
  rcases hp with ⟨d,e,_,he,E,F,ψ,hE,hF,hψ,rfl⟩
  let ρ := reducedDensity ψ
  let P := fun i => localMatrix (F i)
  have htr : ρ.trace=1 := by simp [ρ,reducedDensity_trace,hψ]
  have hP : ∀ i, IsStarProjection (P i) := fun i => localMatrix_isStarProjection (F i) (hF i)
  have hz (i : ι) : ‖TensorProduct.mapL (E i) 1 ψ-TensorProduct.mapL 1 (F i) ψ‖=0 := by
    rw [←tensor_synchronyError_eq E F ψ hE hF]
    simp [synchronyError,hs i true false (by decide),hs i false true (by decide)]
  have hc (i : ι) : Commute (P i) ρ := by
    have h := densityRoot_projection_commutator_le ψ (E i) (F i) (hE i) (hF i)
    rw [hz i,mul_zero] at h
    have hD : Commute (P i) (densityRoot ψ) := sub_eq_zero.mp
      ((rectHSNorm_eq_zero_iff (by norm_num : 0<1) _).mp
        (le_antisymm h (rectHSNorm_nonneg 1 _)))
    simpa only [densityRoot_sq] using hD.mul_right hD
  let τ : Matrix (Fin e) (Fin e) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => (X*ρ).trace
      map_add' := by intro X Y; simp [Matrix.add_mul]
      map_smul' := by intro z X; simp }
  have hτ : τ 1=1 := by simpa [τ] using htr
  have hm : (fun i j => (τ (P i*P j)).re)=tableMoments (tensorTable E F ψ) := by
    funext i j
    have h := density_pair_moment_error_le ψ hψ (E i) (F i) (F j) (hE i) (hF i) (hF j)
    rw [hz i,densityRoot_sq] at h
    have hi := inner_re_symm (𝕜 := ℂ) (TensorProduct.mapL (E i) (F j) ψ) ψ
    change (inner ℂ (TensorProduct.mapL (E i) (F j) ψ) ψ).re=
      (inner ℂ ψ (TensorProduct.mapL (E i) (F j) ψ)).re at hi
    rw [hi] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  refine ⟨e,he,ρ,reducedDensity_nonneg ψ,htr,P,hP,hc,?_⟩
  intro i j a b
  have ht := projection_table_identity τ hτ P (fun i => (hP i).isIdempotentElem.eq) i j a b
  rw [hm] at ht
  rw [hrec]
  exact ht.symm

end SynchronousBinary.QuantumCorrelations
