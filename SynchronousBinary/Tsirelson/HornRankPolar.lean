import SynchronousBinary.VonNeumannPolarIntertwining
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.Tsirelson.RigidTraceMatrix
import Mathlib.Data.Matrix.Block

/-! Polar supports of finite matrix amplifications. This is the only
operator-algebra requirement in the flag rank argument. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

variable {B : Type*} [CStarAlgebra B]

def MatrixPolar (B : Type*) [CStarAlgebra B] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X P Q : Matrix I I B),
    IsStarProjection P → IsStarProjection Q → X * P = X → Q * X = X →
    ∃ V : Matrix I I B, IsStarProjection (star V * V) ∧ IsStarProjection (V * star V) ∧
      X * (star V * V) = X ∧ P * (star V * V) = star V * V ∧ Q * (V * star V) = V * star V

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def amplEquiv (I : Type) [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra H) (f : B ≃⋆ₐ[ℂ] M.toStarSubalgebra) :
    Matrix I I B ≃⋆ₐ[ℂ] Matrix I I M.toStarSubalgebra :=
  { f.toAlgEquiv.mapMatrix with
    map_smul' := by
      intro c X
      apply Matrix.ext
      intro i j
      exact map_smul f c (X i j)
    map_star' := by
      intro X
      apply Matrix.ext
      intro i j
      exact map_star f (X j i) }

open OperatorSupport VonNeumannOrder

theorem polar_of_equiv (M : VonNeumannAlgebra H) (f : B ≃⋆ₐ[ℂ] M.toStarSubalgebra) :
    MatrixPolar B := by
  intro I _ _ X P Q hP hQ hXP hQX
  let N := HilbertMatrix.amplification (I:=I) M
  let e : Matrix I I B ≃⋆ₐ[ℂ] N.toStarSubalgebra :=
    (amplEquiv I M f).trans (HilbertMatrix.amplificationEquiv M)
  obtain ⟨V,_,h₁,h₂,_⟩ := polar_supported N (e X)
  have ha : e P * star (e X) = star (e X) := by
    rw [←map_star,←map_mul,←hP.isSelfAdjoint.star_eq,←star_mul,hXP]
  have hb : e Q * e X = e X := by rw [←map_mul,hQX]
  have hi := support_isProjection N (star (e X))
  have hf := support_isProjection N (e X)
  refine ⟨e.symm V,?_,?_,?_,?_,?_⟩
  · rw [←map_star,←map_mul,h₁]
    exact hi.map e.symm
  · rw [←map_star,←map_mul,h₂]
    exact hf.map e.symm
  · apply (show Function.Injective e from e.injective)
    rw [map_mul e,map_mul e,map_star e,e.apply_symm_apply,h₁]
    apply Subtype.ext
    exact rightSupport_mul _
  · apply (show Function.Injective e from e.injective)
    rw [map_mul e,map_mul e,map_star e,e.apply_symm_apply,h₁]
    apply Subtype.ext
    exact leftSupport_minimal_mul _ _ ((hP.map e).map N.toStarSubalgebra.subtype)
      (congrArg Subtype.val ha)
  · apply (show Function.Injective e from e.injective)
    rw [map_mul e,map_mul e,map_star e,e.apply_symm_apply,h₂]
    apply Subtype.ext
    exact leftSupport_minimal_mul _ _ ((hQ.map e).map N.toStarSubalgebra.subtype)
      (congrArg Subtype.val hb)

theorem polar_vonNeumann (M : VonNeumannAlgebra H) :
    MatrixPolar M.toStarSubalgebra :=
  polar_of_equiv M (.refl _ _)

open MatrixAnalysis Rigid.LinearRepair
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem polar_matrix (d : ℕ) : MatrixPolar (CMatrix d) :=
  polar_of_equiv (full d) (coordinates d).symm

end SynchronousBinary.Tsirelson.Weighted.Horn
