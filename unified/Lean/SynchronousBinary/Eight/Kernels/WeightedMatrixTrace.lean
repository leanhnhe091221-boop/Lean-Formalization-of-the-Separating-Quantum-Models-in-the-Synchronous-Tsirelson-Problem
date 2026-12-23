import SynchronousBinary.Shared.Correlations.TensorMatrixPurification
import Mathlib.Topology.Algebra.StarSubalgebra

/-! A positive density defines a normalized positive trace on its finite matrix centralizer. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def matrixDensityTrace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : 0≤ρ) :
    Matrix (Fin d) (Fin d) ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X => (X*ρ).trace
      map_add' := by intro X Y; simp [Matrix.add_mul]
      map_smul' := by intro z X; simp }
    (by
      intro X hX
      have h := ((Matrix.nonneg_iff_posSemidef.mp hX).mul_mul_conjTranspose_same (CFC.sqrt ρ)).trace_nonneg
      rw [(CFC.sqrt_nonneg ρ).isSelfAdjoint.isHermitian.eq,Matrix.trace_mul_cycle,
        CFC.sqrt_mul_sqrt_self ρ hρ,Matrix.trace_mul_comm] at h
      exact h)

lemma matrixDensityTrace_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (htr : ρ.trace=1) : matrixDensityTrace ρ hρ 1=1 := by
  change ((1 : Matrix (Fin d) (Fin d) ℂ)*ρ).trace=1
  simpa using htr

lemma matrixDensityTrace_cyclic {d : ℕ} (ρ X Y : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (hY : Commute Y ρ) :
    matrixDensityTrace ρ hρ (X*Y)=matrixDensityTrace ρ hρ (Y*X) := by
  change (X*Y*ρ).trace=(Y*X*ρ).trace
  rw [Matrix.mul_assoc,hY.eq,←Matrix.mul_assoc,Matrix.trace_mul_comm (X*ρ) Y,←Matrix.mul_assoc]

def densityCentralizer {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := StarSubalgebra.centralizer ℂ {ρ}

lemma densityCentralizer_mem {d : ℕ} (ρ X : Matrix (Fin d) (Fin d) ℂ) (hρ : 0≤ρ) :
    X ∈ densityCentralizer ρ ↔ Commute X ρ := by
  simp only [densityCentralizer,StarSubalgebra.mem_centralizer_iff,Set.mem_singleton_iff,
    forall_eq,(hρ.isSelfAdjoint).star_eq,and_self]
  exact eq_comm

lemma densityCentralizer_isClosed {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsClosed (densityCentralizer ρ : Set (Matrix (Fin d) (Fin d) ℂ)) :=
  Set.isClosed_centralizer _

def centralizerTrace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : 0≤ρ) :
    densityCentralizer ρ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((matrixDensityTrace ρ hρ).toLinearMap.comp (densityCentralizer ρ).subtype.toLinearMap)
    (fun _ hX => (matrixDensityTrace ρ hρ).map_nonneg hX)

lemma centralizerTrace_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (htr : ρ.trace=1) : centralizerTrace ρ hρ 1=1 :=
  matrixDensityTrace_one ρ hρ htr

lemma centralizerTrace_cyclic {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (X Y : densityCentralizer ρ) :
    centralizerTrace ρ hρ (X*Y)=centralizerTrace ρ hρ (Y*X) :=
  matrixDensityTrace_cyclic ρ X Y hρ ((densityCentralizer_mem ρ Y hρ).mp Y.property)

end SynchronousBinary.QuantumCorrelations
