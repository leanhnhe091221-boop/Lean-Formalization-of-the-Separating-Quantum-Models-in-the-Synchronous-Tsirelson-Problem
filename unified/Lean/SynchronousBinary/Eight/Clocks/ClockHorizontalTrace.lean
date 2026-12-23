import SynchronousBinary.Eight.Clocks.ClockTraceDefinitions
import SynchronousBinary.Eight.Clocks.ClockScalarData
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace
import SynchronousBinary.Shared.Traces.TracialProjectionPairing

/-! The first-order clock coefficient follows from kernel support and the
moments of one, A0 and Y, in every represented matrix amplification. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockTrace
open MatrixSpectral ClockScalar Matrix
open scoped ComplexOrder BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma scalar_horizontal_compression (x : I → ℝ) (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) :
    (1-q x (Equiv.refl I))*horizontal*(1-q x (Equiv.refl I))=
      (1/2:ℂ) • ((1-q x (Equiv.refl I))*(1+A x (Equiv.refl I)+Y x)*(1-q x (Equiv.refl I))) := by
  let π := Equiv.refl I
  have hc (i : I) := (coefficients (x i) (hx i) (hx1 i)).1
  have hs (i : I) := (coefficients (x i) (hx i) (hx1 i)).2
  have hu (i : I) : c (x i)^2+s (x i)^2=1 := by rw [hc i,hs i]; ring
  have hQ : 1-q x π=plane π (fun i => c (x i)^2) (fun i => -(c (x i)*s (x i)))
      (fun i => -(c (x i)*s (x i))) (fun i => s (x i)^2) := by
    ext i j
    cases i <;> cases j <;>
      simp [q,plane,Matrix.one_apply,π] <;> split_ifs <;> simp_all <;> linear_combination hu _
  have hE : horizontal (I := I)=plane π (fun _ => 1) 0 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [horizontal,plane,Matrix.diagonal,π]
  have hL : 1+A x π+Y x=plane π (fun i => 1+(x i:ℂ)) 0 0 (fun i => 1+(x i:ℂ)) := by
    ext i j
    cases i <;> cases j <;>
      simp [A,Y,plane,Matrix.diagonal,Matrix.one_apply,π] <;> split_ifs <;> simp_all
  have hsmul (a b c d : I → ℂ) :
      (1/2:ℂ) • plane π a b c d=plane π ((1/2:ℂ) • a) ((1/2:ℂ) • b)
        ((1/2:ℂ) • c) ((1/2:ℂ) • d) := by
    ext i j
    cases i <;> cases j <;> simp [plane,Matrix.smul_apply]
  change (1-q x π)*horizontal*(1-q x π)=_
  rw [hQ,hE,hL,plane_mul,plane_mul,plane_mul,plane_mul,hsmul]
  congr 1 <;> funext i <;> simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  · linear_combination c (x i)^2*(hc i)-(1+(x i:ℂ))/2*c (x i)^2*(hu i)
  · linear_combination -(c (x i)*s (x i))*(hc i)+(1+(x i:ℂ))/2*c (x i)*s (x i)*(hu i)
  · linear_combination -(c (x i)*s (x i))*(hc i)+(1+(x i:ℂ))/2*c (x i)*s (x i)*(hu i)
  · linear_combination s (x i)^2*(hc i)-(1+(x i:ℂ))/2*s (x i)^2*(hu i)

theorem horizontal_trace_of_kernel {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : Matrix (I ⊕ I) (I ⊕ I) A ≃⋆ₐ[ℂ] B)
    (τ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (x : I → ℝ) (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (G : B) (hG : IsStarProjection G)
    (hker : Φ (scalarEmbedding (q x (Equiv.refl I)))*G=0) :
    τ (Φ (scalarEmbedding (horizontal (I := I)))*G)=
      (1/2:ℂ)*(τ G+τ (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*G)+
        τ (Φ (scalarEmbedding (Y x))*G)) := by
  let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := A))
  let Q := φ (q x (Equiv.refl I))
  let E := φ (horizontal (I := I))
  let L := φ (1+ClockScalar.A x (Equiv.refl I)+Y x)
  change Q*G=0 at hker
  have hQ : IsStarProjection Q := (q_projection x (Equiv.refl I) hx hx1).map φ
  have hleft : (1-Q)*G=G := by rw [sub_mul,one_mul]; change G-_=_; rw [hker,sub_zero]
  have hright : G*(1-Q)=G := by
    simpa only [star_mul,hG.isSelfAdjoint.star_eq,hQ.one_sub.isSelfAdjoint.star_eq] using congrArg star hleft
  have he : (1-Q)*E*(1-Q)=(1/2:ℂ) • ((1-Q)*L*(1-Q)) := by
    simpa only [map_mul,map_sub,map_one,map_smul,StarAlgHom.comp_apply] using
      congrArg φ (scalar_horizontal_compression x hx hx1)
  have pair (X : B) : τ (X*G)=τ (((1-Q)*X*(1-Q))*G) := by
    rw [mul_assoc ((1-Q)*X),hleft,htr ((1-Q)*X) G,←mul_assoc,hright,htr G X]
  change τ (E*G)=_
  rw [pair E,he,smul_mul_assoc,map_smul,smul_eq_mul,←pair L]
  simp only [L,φ,map_add,map_one,StarAlgHom.comp_apply,add_mul,one_mul,map_add]
  rfl

end SynchronousBinary.ClockTrace
