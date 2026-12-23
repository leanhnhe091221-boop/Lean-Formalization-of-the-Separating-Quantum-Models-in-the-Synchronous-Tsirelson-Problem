import SynchronousBinary.Six.Analysis.SixAccretiveDeterminant
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Folding a finite projection into a fixed root corner. Padding by one on
the orthogonal complement contributes zero logarithm. A rectangular pair
of inverse corner maps transfers the log determinant with its exact trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real
open scoped CStarAlgebra ComplexOrder Ring
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

structure Folding (p : A) (B : Type*) [CStarAlgebra B] where
  embed : B →⋆ₙₐ[ℂ] A
  project : A →L[ℂ] B
  unit : embed 1=p
  back : ∀ b,project (embed b)=b
  cut : ∀ x,embed (project x)=p*x*p

namespace Folding
variable {p : A} (P : Folding p B) (pr : IsStarProjection p)
include P
lemma supported_left (b : B) : p*P.embed b=P.embed b := by rw [show p*P.embed b=P.embed 1*P.embed b from congrArg (·*P.embed b) P.unit.symm,←map_mul,one_mul]
lemma supported_right (b : B) : P.embed b*p=P.embed b := by rw [show P.embed b*p=P.embed b*P.embed 1 from congrArg (P.embed b*·) P.unit.symm,←map_mul,mul_one]
lemma injective : Function.Injective P.embed := Function.LeftInverse.injective P.back
include pr
lemma project_one : P.project 1=1 := P.injective (by rw [P.cut,mul_one,pr.isIdempotentElem.eq,P.unit])
lemma project_star (b : A) : P.project (star b)=star (P.project b) := by
  apply P.injective; rw [P.cut,map_star,P.cut,star_mul,star_mul,pr.isSelfAdjoint.star_eq,mul_assoc]
lemma project_norm (b : A) : ‖P.project b‖≤‖b‖ := by
  have h := NonUnitalStarAlgHom.norm_map P.embed P.injective (P.project b)
  rw [←h,P.cut]; exact ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le p pr))).trans ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le p pr)))

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
lemma project_nonneg {b : A} (hb : 0≤b) : 0≤P.project b := by
  have h : 0≤P.embed (P.project b) := by rw [P.cut]; simpa only [pr.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hb p
  have sa : IsSelfAdjoint (P.project b) := by rw [IsSelfAdjoint,←P.project_star pr,hb.isSelfAdjoint.star_eq]
  have e := Path.pos_natural P.embed (P.project b) sa
  rw [(CFC.posPart_eq_self _).mpr h] at e; exact (CFC.posPart_eq_self _).mp (P.injective e)
lemma project_mono : Monotone P.project := fun x y xy=> sub_nonneg.mp (by rw [←map_sub]; exact P.project_nonneg pr (sub_nonneg.mpr xy))

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma fill_det (τ : A →L[ℝ] ℝ) (σ : B →L[ℝ] ℝ) (pres : ∀ b,τ (P.embed b)=σ b) {x : A} (u : IsUnit (P.project x)) :
    determinant τ (fill p x)=determinant σ (P.project x) := by
  let q := 1-p; let a := P.project x; let g := star a*a; let G := star (fill p x)*fill p x
  have zeroL (b) : q*P.embed b=0 := by dsimp [q]; rw [sub_mul,one_mul,P.supported_left,sub_self]
  have zeroR (b) : P.embed b*q=0 := by dsimp [q]; rw [mul_sub,mul_one,P.supported_right,sub_self]
  have gram : G=P.embed g+q := by change star (p*x*p+q)*(p*x*p+q)=_; rw [←P.cut,star_add,←map_star,pr.one_sub.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,zeroL,zeroR,zero_add,add_zero,pr.one_sub.isIdempotentElem.eq,←map_mul]
  have gu : IsUnit g := u.star.mul u
  have Gunit : IsUnit G := by
    let d := P.embed g⁻¹ʳ+q
    have l : G*d=1 := by rw [gram]; dsimp only [d]; rw [add_mul,mul_add,mul_add,zeroL,zeroR,zero_add,add_zero,pr.one_sub.isIdempotentElem.eq,←map_mul,Ring.mul_inverse_cancel _ gu,P.unit]; change p+(1-p)=1; abel
    have r : d*G=1 := by rw [gram]; dsimp only [d]; rw [add_mul,mul_add,mul_add,zeroL,zeroR,zero_add,add_zero,pr.one_sub.isIdempotentElem.eq,←map_mul,Ring.inverse_mul_cancel _ gu,P.unit]; change p+(1-p)=1; abel
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_,l⟩,⟨_,r⟩⟩
  have ct : ContinuousOn Real.log (spectrum ℝ G) := Real.continuousOn_log.mono (fun t ht e=>((spectrum.zero_notMem_iff ℝ).mpr Gunit) (e ▸ ht))
  have cf : ContinuousOn Real.log (spectrum ℝ g) := Real.continuousOn_log.mono (fun t ht e=>((spectrum.zero_notMem_iff ℝ).mpr gu) (e ▸ ht))
  have sg : IsSelfAdjoint G := by dsimp [G]; exact IsSelfAdjoint.star_mul_self _
  have sa : IsSelfAdjoint g := IsSelfAdjoint.star_mul_self _
  have pq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,pr.isIdempotentElem.eq,sub_self]
  have Gp : G*p=P.embed g := by rw [gram,add_mul,P.supported_right,show q*p=0 by dsimp [q]; rw [sub_mul,one_mul,pr.isIdempotentElem.eq,sub_self],add_zero]
  have Gq : G*q=(1:ℝ) • q := by rw [gram,add_mul,zeroR,pr.one_sub.isIdempotentElem.eq,zero_add,one_smul]
  have col : cfc Real.log G*p=P.embed (cfc Real.log g) := by
    let S := spectrum ℝ G ∪ spectrum ℝ g
    let inc (b : spectrum ℝ g) : S := ⟨b.val,Or.inr b.property⟩
    let cut (b : spectrum ℝ G) : S := ⟨b.val,Or.inl b.property⟩
    let Sg (k : C(S,ℝ)) : C(spectrum ℝ g,ℝ) := ⟨fun t=>k (inc t), k.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    let SG (k : C(S,ℝ)) : C(spectrum ℝ G,ℝ) := ⟨fun t=>k (cut t), k.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    have compact : IsCompact S := (spectrum.isCompact (𝕜:=ℝ) G).union (spectrum.isCompact (𝕜:=ℝ) g)
    let : CompactSpace S := isCompact_iff_compactSpace.mp compact
    have cg : Continuous (fun k : C(S,ℝ)=>Sg k) := ContinuousMap.continuous_precomp (⟨inc,continuous_subtype_val.subtype_mk _⟩ : C(spectrum ℝ g,S))
    have cG : Continuous (fun k : C(S,ℝ)=>SG k) := ContinuousMap.continuous_precomp (⟨cut,continuous_subtype_val.subtype_mk _⟩ : C(spectrum ℝ G,S))
    have ind (k : C(S,ℝ)) : cfcHom sg (SG k)*p=P.embed (cfcHom sa (Sg k)) := by
      induction k using ContinuousMap.induction_on_of_compact with
      | const t => change (cfcHom sg (algebraMap ℝ _ t))*p=P.embed (cfcHom sa (algebraMap ℝ _ t)); rw [AlgHomClass.commutes,AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,←Complex.coe_smul t (1:B),map_smul,P.unit,Complex.coe_smul]
      | id => change cfcHom sg ((ContinuousMap.id ℝ).restrict _)*p=P.embed (cfcHom sa ((ContinuousMap.id ℝ).restrict _)); rw [cfcHom_id,cfcHom_id,Gp]
      | star_id => change cfcHom sg (star ((ContinuousMap.id ℝ).restrict _))*p=P.embed (cfcHom sa (star ((ContinuousMap.id ℝ).restrict _))); rw [map_star,map_star,cfcHom_id,cfcHom_id,sa.star_eq,sg.star_eq,Gp]
      | add a b ha hb => change cfcHom sg (SG a+SG b)*p=P.embed (cfcHom sa (Sg a+Sg b)); rw [map_add,map_add,add_mul,ha,hb,map_add]
      | mul a b ha hb => change cfcHom sg (SG a*SG b)*p=P.embed (cfcHom sa (Sg a*Sg b)); rw [map_mul,map_mul,mul_assoc,hb,←P.supported_left (cfcHom sa (Sg b)),←mul_assoc,ha,map_mul]
      | frequently h' hh =>
        have c1 : Continuous (fun k : C(S,ℝ)=>cfcHom sg (SG k)*p) := ((cfcHom_continuous sg).comp cG).mul continuous_const
        have c2 := (map_continuous P.embed).comp ((cfcHom_continuous sa).comp cg)
        exact (isClosed_eq c1 c2).mem_of_frequently_of_tendsto hh Filter.tendsto_id
    have cfS : ContinuousOn Real.log S := Real.continuousOn_log.mono (fun z hz=>hz.elim (fun m e=>(spectrum.zero_notMem_iff ℝ |>.mpr Gunit) (e ▸ m)) (fun m e=>(spectrum.zero_notMem_iff ℝ |>.mpr gu) (e ▸ m)))
    let k : C(S,ℝ) := ⟨fun z=>Real.log z.val,continuousOn_iff_continuous_domRestrict.mp cfS⟩
    rw [cfc_apply _ _ sg ct,cfc_apply _ _ sa cf]; exact ind k
  have zero := Front.cfc_column G q sg 1 Gq Real.log ct; rw [Real.log_one,zero_smul] at zero
  have whole : cfc Real.log G=P.embed (cfc Real.log g) := by rw [←mul_one (cfc Real.log G),←show p+q=1 by dsimp [q]; abel,mul_add,col,zero,add_zero]
  change τ (cfc Real.log G)/2=σ (cfc Real.log g)/2; rw [whole,pres]

end Folding
end SynchronousBinary.Six.Path.LogTrace
