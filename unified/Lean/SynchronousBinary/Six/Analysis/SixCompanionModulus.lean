import SynchronousBinary.Six.Analysis.SixSylvesterBlocks

/-! Squared modulus of the companion's actual rectangular block. This isolates
both endpoint zeros, including any extra endpoint mass in a competing model. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
lemma corrected_square (H C : A) (hu : IsUnit H) (δ : ℝ) (sqsum : H^2+C^2=(1+δ^2) • (1:A))
    (anti : H*C+C*H=(2*δ) • (1:A)) :
    (C-δ • H⁻¹ʳ)^2 = (1-H^2)*(1-δ^2 • (H⁻¹ʳ)^2) := by
  let g := H⁻¹ʳ
  have hg : H*g=1 := Ring.mul_inverse_cancel _ hu; have gh : g*H=1 := Ring.inverse_mul_cancel _ hu
  have rel := congrArg (fun z => g*z*g) anti
  have a : g*(H*C)*g=C*g := by rw [←mul_assoc g H,gh,one_mul]
  have b : g*(C*H)*g=g*C := by rw [mul_assoc,mul_assoc C H,hg,mul_one]
  change g*(H*C+C*H)*g=g*((2*δ) • 1)*g at rel
  rw [mul_add,add_mul,a,b,mul_smul_comm,mul_one,smul_mul_assoc] at rel
  have h2 : H^2*g^2=1 := by rw [sq,sq,mul_assoc,←mul_assoc H g g,hg,one_mul,hg]
  change (C-δ • g)^2 = _
  calc _ = C^2-δ • (C*g+g*C)+δ^2 • (g*g) := by simp only [sq,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]; module
       _ = (1+δ^2) • (1:A)-H^2-δ^2 • g^2 := by rw [rel,show C^2 = (1+δ^2) • (1:A)-H^2 by rw [←sqsum]; abel]; simp only [sq]; module
       _ = _ := by rw [mul_sub,mul_one,mul_smul_comm,sub_mul,one_mul,h2]; module

omit [PartialOrder A] [StarOrderedRing A] in
private lemma square_on_proj (p h : A) (hp : IsStarProjection p) (c : Commute p h) : (h*p)^2=h^2*p := by
  rw [sq,sq,mul_assoc h p,←mul_assoc p h,c.eq,mul_assoc h p,hp.isIdempotentElem.eq,mul_assoc]

/-- Formula `W* W = wδ(A)²` in the positive support of the pair. -/
theorem companion_modulus (H C : A) (S : Sides H) (sh : IsSelfAdjoint H) (sc : IsSelfAdjoint C) (hu : IsUnit H) (δ : ℝ)
    (sqsum : H^2+C^2=(1+δ^2) • (1:A)) (hc : H*C+C*H=(2*δ) • (1:A))
    (hz : (C-δ • H⁻¹ʳ)*H= -(H*(C-δ • H⁻¹ʳ))) :
    let W := S.F*C*S.E
    star W*W=(S.E-(H⁺)^2)*(S.E-δ^2 • (H⁻¹ʳ*S.E)^2) := by
  let Z := C-δ • H⁻¹ʳ
  have sz : IsSelfAdjoint Z := sc.sub ((IsSelfAdjoint.all δ).smul sh.ringInverse)
  have swap := (anti_swaps_sides sh hu S hz).1
  change Z*S.E=S.F*Z at swap
  have ei := commute_inv_of_commute hu (S.fComm sh)
  have wz : S.F*C*S.E=Z*S.E := by
    calc _ = S.F*(Z*S.E)+δ • (S.F*H⁻¹ʳ*S.E) := by rw [show C=Z+δ • H⁻¹ʳ from (sub_add_cancel _ _).symm]; simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
         _ = _ := by rw [swap,←mul_assoc,S.fproj.isIdempotentElem.eq,ei.eq,mul_assoc,S.orth',mul_zero,smul_zero,add_zero]
  have e2 : S.E*(1-H^2)=S.E-(H⁺)^2 := by rw [mul_sub,mul_one,(S.eComm sh).pow_right 2 |>.eq,←square_on_proj S.E H S.eproj (S.eComm sh),S.He sh]
  have inv2 : (1-δ^2 • (H⁻¹ʳ)^2)*S.E=S.E-δ^2 • (H⁻¹ʳ*S.E)^2 := by
    rw [sub_mul,one_mul,smul_mul_assoc,square_on_proj _ _ S.eproj (commute_inv_of_commute hu (S.eComm sh))]
  calc star (S.F*C*S.E)*(S.F*C*S.E)=S.E*(Z^2)*S.E := by rw [wz,star_mul,sz.star_eq,S.eproj.isSelfAdjoint.star_eq,sq]; simp only [mul_assoc]
       _ = _ := by rw [show Z^2=_ from corrected_square H C hu δ sqsum hc,←mul_assoc S.E, mul_assoc _ (1-δ^2 • (H⁻¹ʳ)^2),e2,inv2]

end SynchronousBinary.Six.Front
