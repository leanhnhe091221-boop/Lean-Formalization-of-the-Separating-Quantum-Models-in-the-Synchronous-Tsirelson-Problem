import SynchronousBinary.Shared.Traces.TracialGNSVonNeumannDefinitions
import SynchronousBinary.Shared.Traces.VonNeumannVectorTrace
import Mathlib.Tactic.LinearCombination

/-! The GNS vacuum is tracial on the entire right commutant, with no faithfulness
assumption on the original C-star trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))

lemma gns_commutant_star_vacuum_norm_le (T : τ.GNS →L[ℂ] τ.GNS)
    (hT : T∈vonNeumannAlgebra τ htr) : ‖star T (vacuum τ)‖≤‖T (vacuum τ)‖ := by
  have hb (p : τ.PreGNS) :
      ‖inner ℂ (star T (vacuum τ)) (p : τ.GNS)‖≤‖(p : τ.GNS)‖*‖T (vacuum τ)‖ := by
    let R := rightRepresentation τ htr (MulOpposite.op (τ.ofPreGNS p))
    have hc := ((vonNeumann_mem_iff τ htr T).mp hT (MulOpposite.op (τ.ofPreGNS p))).symm
    have hv : R (vacuum τ)=(p : τ.GNS) := by simp [R]
    have hn : ‖star R (vacuum τ)‖=‖(p : τ.GNS)‖ := by
      dsimp [R]
      rw [← map_star,right_vacuum]
      simp only [MulOpposite.unop_star,MulOpposite.unop_op,UniformSpace.Completion.norm_coe]
      rw [preGNS_norm_star τ htr]
      simp
    have he : inner ℂ (star T (vacuum τ)) (p : τ.GNS)=
        inner ℂ (star R (vacuum τ)) (T (vacuum τ)) := by
      rw [← hv]
      change inner ℂ (T.adjoint (vacuum τ)) (R (vacuum τ))=_
      rw [T.adjoint_inner_left]
      have ha := congrArg (fun X : τ.GNS →L[ℂ] τ.GNS => X (vacuum τ)) hc
      change T (R (vacuum τ))=R (T (vacuum τ)) at ha
      rw [ha]
      exact (R.adjoint_inner_left _ _).symm
    rw [he]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hn])
  have hall (v : τ.GNS) : ‖inner ℂ (star T (vacuum τ)) v‖≤‖v‖*‖T (vacuum τ)‖ := by
    induction v using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_le <;> fun_prop
    | ih p => exact hb p
  have h := hall (star T (vacuum τ))
  simp only [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  nlinarith [norm_nonneg (star T (vacuum τ)),norm_nonneg (T (vacuum τ))]

lemma gns_commutant_star_vacuum_norm (T : τ.GNS →L[ℂ] τ.GNS)
    (hT : T∈vonNeumannAlgebra τ htr) : ‖star T (vacuum τ)‖=‖T (vacuum τ)‖ := by
  apply le_antisymm (gns_commutant_star_vacuum_norm_le τ htr T hT)
  simpa only [star_star] using gns_commutant_star_vacuum_norm_le τ htr (star T) (star_mem hT)

private lemma cyclic_of_star_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (h : ∀ X, φ (star X*X)=φ (X*star X)) (a b : A) : φ (a*b)=φ (b*a) := by
  have h₁ := h (a+star b)
  have h₂ := h (a+Complex.I • star b)
  simp only [star_add,star_smul,star_star,Complex.star_def,Complex.conj_I,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul] at h₁ h₂
  have hb := h (star b)
  simp only [star_star] at hb
  linear_combination (norm := (ring_nf; norm_num [Complex.I_sq, pow_succ]; ring)) -(1/2:ℂ)*h₁ - (Complex.I/2)*h₂ +
    ((1+Complex.I)/2)*(h a) + ((1+Complex.I)/2)*hb

def vonNeumannTrace : (vonNeumannAlgebra τ htr).toStarSubalgebra →ₚ[ℂ] ℂ :=
  VonNeumannProjection.vectorTrace (vonNeumannAlgebra τ htr) (vacuum τ)

lemma vonNeumannTrace_cyclic (a b : (vonNeumannAlgebra τ htr).toStarSubalgebra) :
    vonNeumannTrace τ htr (a*b)=vonNeumannTrace τ htr (b*a) := by
  apply cyclic_of_star_mul (vonNeumannTrace τ htr).toLinearMap
  intro T
  have he := VonNeumannProjection.vectorTrace_star_mul (vonNeumannAlgebra τ htr) (vacuum τ) (star T)
  simp only [star_star] at he
  change VonNeumannProjection.vectorTrace (vonNeumannAlgebra τ htr) (vacuum τ) (star T*T)=
    VonNeumannProjection.vectorTrace (vonNeumannAlgebra τ htr) (vacuum τ) (T*star T)
  rw [VonNeumannProjection.vectorTrace_star_mul,he]
  change inner ℂ ((T : τ.GNS →L[ℂ] τ.GNS) (vacuum τ)) ((T : τ.GNS →L[ℂ] τ.GNS) (vacuum τ))=
    inner ℂ (star (T : τ.GNS →L[ℂ] τ.GNS) (vacuum τ)) (star (T : τ.GNS →L[ℂ] τ.GNS) (vacuum τ))
  simp only [inner_self_eq_norm_sq_to_K,gns_commutant_star_vacuum_norm τ htr _ T.property]

end SynchronousBinary.TracialGNS
