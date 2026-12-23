import SynchronousBinary.Shared.Projections.AmplifiedTracialPairing
import SynchronousBinary.Shared.Analysis.ScalarMatrixEmbedding
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Constructing the unnormalized matrix trace on a concrete C-star
representation of a matrix amplification, including positivity and trace mass. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open Matrix
open scoped ComplexOrder BigOperators
variable {I A B : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def matrixTrace (ρ : A →ₚ[ℂ] ℂ) : Matrix I I A →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ρ (X i i)
  map_add' X Y := by simp only [Matrix.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

lemma matrixTrace_square_nonneg (ρ : A →ₚ[ℂ] ℂ) (X : Matrix I I A) :
    0≤matrixTrace ρ (star X*X) := by
  change 0≤∑ i, ρ ((Xᴴ*X) i i)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => ρ.map_nonneg (star_mul_self_nonneg _)))

def representedTrace (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ) : B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((matrixTrace ρ).comp Φ.symm.toAlgEquiv.toLinearEquiv.toLinearMap) (by
    intro b hb
    rw [StarOrderedRing.nonneg_iff] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem b hb =>
      obtain ⟨a,rfl⟩ := hb
      change 0≤matrixTrace ρ (Φ.symm (star a*a))
      rw [map_mul,map_star]
      exact matrixTrace_square_nonneg ρ _
    | zero => simp
    | add b c _ _ hb hc => simpa only [map_add] using add_nonneg hb hc)

@[simp] lemma representedTrace_apply (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ) (b : B) :
    representedTrace Φ ρ b=∑ i, ρ (Φ.symm b i i) := rfl

lemma representedTrace_map (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ) (X : Matrix I I A) :
    representedTrace Φ ρ (Φ X)=∑ i, ρ (X i i) := by
  rw [representedTrace_apply,Φ.symm_apply_apply]

theorem representedTrace_properties (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a)) :
    representedTrace Φ ρ 1=(Fintype.card I:ℂ) ∧
      ∀ a b, representedTrace Φ ρ (a*b)=representedTrace Φ ρ (b*a) := by
  constructor
  · simp only [representedTrace_apply,map_one,Matrix.one_apply_eq,hρ,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
  · intro a b
    simp only [representedTrace_apply,map_mul]
    exact amplified_trace_cyclic ρ.toLinearMap.toAddMonoidHom htr _ _

lemma representedTrace_block_square (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ)
    (P Q : Matrix I I A) (U : B) :
    representedTrace Φ ρ (star (Φ P*U*Φ Q)*(Φ P*U*Φ Q))=
      ∑ i, ρ ((star (P*Φ.symm U*Q)*(P*Φ.symm U*Q)) i i) := by
  simp only [representedTrace_apply,map_mul,map_star,Φ.symm_apply_apply]

end SynchronousBinary.MatrixSpectral
