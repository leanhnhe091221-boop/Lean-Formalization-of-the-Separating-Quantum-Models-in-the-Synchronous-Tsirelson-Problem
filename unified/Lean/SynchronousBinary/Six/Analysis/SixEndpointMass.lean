import SynchronousBinary.Six.Geometry.SixPairFaces

/-! Endpoint masses of a biased pair, derived from its two marginals. The
comparison is exact even if the realizing factor has extra mass at either
endpoint, and the unpaired part at +1 is not assumed to be the entire eigenspace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder OperatorSupport ProjectionDifference
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A]

lemma trace_anti_zero (τ : A →ₗ[ℝ] ℝ) (tr : ∀ x y,τ (x*y)=τ (y*x)) {h z : A} (hu : IsUnit h) (anti : z*h= -(h*z)) : τ z=0 := by
  have e := congrArg (fun a => τ (a*h⁻¹ʳ)) anti
  change τ (z*h*h⁻¹ʳ)=τ ((-(h*z))*h⁻¹ʳ) at e
  rw [mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one,neg_mul,map_neg,tr (h*z),←mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul] at e
  linarith

lemma inverse_on_eigen {h e : A} (hu : IsUnit h) {a : ℝ} (ha : a≠0) (ev : h*e=a • e) : h⁻¹ʳ*e=a⁻¹ • e := by
  have he := congrArg (fun x => a⁻¹ • (h⁻¹ʳ*x)) ev
  simp only [←mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul,mul_smul_comm,smul_smul,inv_mul_cancel₀ ha,one_smul] at he
  exact he.symm

lemma distinct_eigen_orth {h e f : A} (sh : IsSelfAdjoint h) (se : IsSelfAdjoint e) {a b : ℝ}
    (ha : h*e=a • e) (hb : h*f=b • f) (ne : a≠b) : e*f=0 := by
  have eh : e*h=a • e := by simpa only [star_mul,sh.star_eq,se.star_eq,star_smul,star_trivial] using congrArg star ha
  have eq : (a-b) • (e*f)=0 := by rw [sub_smul,←smul_mul_assoc,←eh,mul_assoc,hb,mul_smul_comm,sub_self]
  simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul,smul_zero] using congrArg ((a-b)⁻¹ • ·) eq

variable [PartialOrder A] [StarOrderedRing A]

structure Faces (H : A) (δ : ℝ) where
  S : A
  e : A
  f : A
  u : A
  v : A
  sP : IsStarProjection S
  eP : IsStarProjection e
  fP : IsStarProjection f
  uP : IsStarProjection u
  vP : IsStarProjection v
  posOne : H*e=e
  negOne : H*f= -f
  posDelta : H*u=δ • u
  negDelta : H*v=(-δ) • v
  covers : e+f+u+v=1-S

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem support_commute_of_anti (M : VonNeumannAlgebra V) (h z : M.toStarSubalgebra) (sh : IsSelfAdjoint h)
    (sz : IsSelfAdjoint z) (anti : z*h= -(h*z)) : Commute h (support M z) := by
  have hh : h*z= -(z*h) := by rw [anti,neg_neg]
  have c : Commute h (star z*z) := by
    change h*(star z*z)=(star z*z)*h
    rw [sz.star_eq,←mul_assoc h z,hh,neg_mul,mul_assoc z h,hh,mul_neg,neg_neg,mul_assoc]
  have eq := support_commute M h (star z*z) sh c
  rw [support_star_mul,sz.star_eq] at eq; exact eq

/-- Exact masses and decomposition of the residual corner of the tilted companion. -/
theorem pair_faces (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₗ[ℝ] ℝ) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ α : ℝ) (d0 : 0<δ) (d1 : δ<1)
    (m₀ : τ (p+q-1)=0) (m₁ : τ (p-q)=α) :
    let H := biased p q δ; let C := companion p q δ; let Z := C-δ • H⁻¹ʳ
    ∃ B : Faces H δ, B.S=support M Z ∧ Commute H B.S ∧ Z*H= -(H*Z) ∧
      τ B.u=τ B.v ∧ τ B.e-τ B.f=α := by
  let H := biased p q δ; let C := companion p q δ; let Z := C-δ • H⁻¹ʳ
  have sh := biased_selfAdjoint p q hp hq δ
  obtain ⟨hu,sc,_,_,sq,_,hz,zh⟩ := pair_relations p q hp hq δ d0 d1
  have sz : IsSelfAdjoint Z := sc.sub ((IsSelfAdjoint.all δ).smul sh.ringInverse)
  have anti : Z*H= -(H*Z) := by
    have dk := difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
    rw [zh,hz,dk,neg_mul,smul_neg]
  let S := support M Z
  let J := 1-S
  have sp : IsStarProjection S := support_isProjection M Z
  have sZ : S*Z=Z := support_mul M _
  have zs : Z*S=Z := by simpa only [star_mul,sz.star_eq,sp.isSelfAdjoint.star_eq] using congrArg star sZ
  have comm : Commute H S := support_commute_of_anti M H Z sh sz anti
  have jC : C*J=δ • (H⁻¹ʳ*J) := by
    have jz : Z*J=0 := by rw [mul_sub,mul_one,zs,sub_self]
    rwa [show Z=C-δ • H⁻¹ʳ from rfl,sub_mul,sub_eq_zero,smul_mul_assoc] at jz
  obtain ⟨e,f,u,v,he,hf,hu',hv,ee,ff,uu,vv,cov⟩ := four_characters H C J sh hu sp.one_sub
    ((Commute.one_right H).sub_right comm) δ d0 d1 sq jC
  let B : Faces H δ := ⟨S,e,f,u,v,sp,he,hf,hu',hv,ee,ff,uu,vv,cov⟩
  have hmass : τ H=α := by simp only [H,biased,map_add,map_smul,smul_eq_mul,m₀,m₁,mul_zero,add_zero]
  have cmass : τ C=δ*α := by simp only [C,companion,map_add,map_smul,smul_eq_mul,m₀,m₁,zero_add]
  have z0 : τ Z=0 := trace_anti_zero τ tr hu anti
  have HJ (X : M.toStarSubalgebra) (s : IsSelfAdjoint X) (a : Z*X= -(X*Z)) : τ (X*J)=τ X := by
    rw [mul_sub,mul_one,map_sub,trace_anti_support M τ tr X Z s sz a,sub_zero]
  have h1 := HJ H sh anti
  have h2 := HJ H⁻¹ʳ sh.ringInverse (inv_anti hu anti)
  rw [←cov,mul_add,mul_add,mul_add,ee,ff,uu,vv,map_add,map_add,map_add,map_neg,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hmass] at h1
  have ie := inverse_on_eigen hu one_ne_zero (by simpa using ee : H*e=(1:ℝ) • e)
  have if' := inverse_on_eigen hu (neg_ne_zero.mpr one_ne_zero) (by simpa using ff : H*f=(-1:ℝ) • f)
  have iu := inverse_on_eigen hu d0.ne' uu
  have iv := inverse_on_eigen hu (neg_ne_zero.mpr d0.ne') vv
  rw [←cov,mul_add,mul_add,mul_add,ie,if',iu,iv] at h2
  simp only [inv_one,inv_neg,one_smul,neg_smul,map_add,map_neg,map_smul,smul_eq_mul] at h2
  change τ (C-δ • H⁻¹ʳ)=0 at z0
  rw [map_sub,map_smul,smul_eq_mul,cmass,sub_eq_zero] at z0
  have Δ : (1-δ^2)*(τ u-τ v)=0 := by
    have l := congrArg (δ*·) h2
    field_simp [d0.ne'] at l
    nlinarith only [l,h1,z0,congrArg (δ*·) h1,congrArg (δ*·) z0]
  have same := (mul_eq_zero.mp Δ).resolve_left (by nlinarith [mul_pos (sub_pos.mpr d1) (by linarith : 0<1+δ)])
  refine ⟨B,rfl,comm,anti,sub_eq_zero.mp same,?_⟩
  change τ e-τ f=α; rw [sub_eq_zero.mp same] at h1; linarith only [h1]

end SynchronousBinary.Six.Front
