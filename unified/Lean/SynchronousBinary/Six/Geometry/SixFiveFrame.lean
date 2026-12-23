import SynchronousBinary.Six.Analysis.SixHorizontalShift
import SynchronousBinary.Shared.Traces.VonNeumannPositiveNormality

/-! Recovery of the two supports, the cyclic horizontal shift, the unpaired
trace, and the inverse pairings in Lemma `front-five`. Commutation with the
digit is *not* inferred from the five rows. That is a sixth-row limit condition. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder OperatorSupport VonNeumannFactor VonNeumannProjection
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Five-row data in a diffuse factor, with the two *actual* off-diagonal
blocks and a common horizontal shift. Corner inverses are the horizontal
restrictions of the genuine full-space inverses. -/
structure FiveFrame (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (H G C K B : M.toStarSubalgebra)
    (γ r d t α : ℝ) where
  E : M.toStarSubalgebra
  F : M.toStarSubalgebra
  S : Sides H
  S' : Sides G
  e₀ : S.E=E
  f₀ : S.F=F
  e₁ : S'.E=E
  f₁ : S'.F=F
  supE : E=support M H⁺
  supF : F=support M H⁻
  commonNeg : H⁻=G⁻
  bLe : B≤E
  shiftLaw : G⁺=γ • H⁺-r • B
  m₀ : Matching M E F H⁺ H⁻
  m₁ : Matching M E F G⁺ H⁻
  rootMass₀ : (τ m₀.root).re=α
  rootMass₁ : (τ m₁.root).re=α
  mass : (τ E).re=(1+α)/2
  T : PartialIsometry M
  Ti : T.initial=E
  Tf : T.final=E
  transport : star T.val*H⁺*T.val=G⁺
  forward : T.val*(E-m₁.root)=star m₀.v.val*m₁.v.val
  backward : star T.val*(E-m₀.root)=star m₁.v.val*m₀.v.val
  bounds : d • E ≤ H⁺ ∧ H⁺≤E ∧ d • E≤G⁺ ∧ G⁺≤E ∧ d • F≤H⁻ ∧ H⁻≤F
  polar₀ : m₀.v.val*CFC.abs (F*C*E)=F*C*E
  polar₁ : m₁.v.val*CFC.abs (F*K*E)=F*K*E
  diag₀ : E*C*E=d • (H⁻¹ʳ*E) ∧ F*C*F=d • (H⁻¹ʳ*F)
  diag₁ : E*K*E=t • (G⁻¹ʳ*E) ∧ F*K*F=t • (G⁻¹ʳ*F)
  invPair₀ : τ (B*(H⁻¹ʳ*E))=τ (B*C)/(d:ℂ)
  invPair₁ : τ (B*(G⁻¹ʳ*E))=τ (B*K)/(t:ℂ)

private theorem inverse_pairing (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (E B C Y : M.toStarSubalgebra) (eb : E*B=B) (be : B*E=B) (δ : ℝ) (hδ : 0<δ) (eq : E*C*E=δ • Y) :
    τ (B*Y)=τ (B*C)/(δ:ℂ) := by
  have he : τ (B*(E*C*E))=τ (B*C) := by rw [←mul_assoc,←mul_assoc,be,tr (B*C) E,←mul_assoc,eb]
  rw [eq,mul_smul_comm,←Complex.coe_smul,map_smul,smul_eq_mul] at he
  apply (eq_div_iff (by exact_mod_cast hδ.ne' : (δ:ℂ)≠0)).mpr
  rw [mul_comm]; exact he

/-- Recover the full five-row structural data after the common-negative-square
identity. The root projections of the two matchings may be different. -/
theorem recover_frame (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (fac : IsFactor M)
    (dif : Diffuse M) (norm : NormalOnProjections M τ) (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (faith : ∀ x, τ (star x*x)=0 → x=0) (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i))
    (γ r d t α : ℝ) (t0 : 0<t) (td : t<d) (d1 : d<1) (a0 : 0≤α)
    (hs₀ : (τ (Q 0+Q 1-1)).re=0) (hs₁ : (τ (Q 2+Q 3-1)).re=0)
    (hm₀ : (τ (Q 0-Q 1)).re=α) (hm₁ : (τ (Q 2-Q 3)).re=α)
    (neg : (biased (Q 0) (Q 1) d)⁻=(biased (Q 2) (Q 3) t)⁻) (bz : Q 4*(biased (Q 0) (Q 1) d)⁻=0)
    (rec : (biased (Q 2) (Q 3) t)⁺=γ • (biased (Q 0) (Q 1) d)⁺-r • Q 4) :
    Nonempty (FiveFrame M τ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
      (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α) := by
  let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t
  obtain ⟨s₀,z₀,v₀,e₀,f₀,zp₀,zle₀,zm₀,ze₀,vi₀,vf₀,tr₀,w₀,ce₀,cf₀⟩ := completed_pair M fac τ dif norm tr faith _ _ (hp 0) (hp 1) d α (t0.trans td) d1 a0 hs₀ hm₀
  obtain ⟨s₁,z₁,v₁,e₁,f₁,zp₁,zle₁,zm₁,ze₁,vi₁,vf₁,tr₁,w₁,ce₁,cf₁⟩ := completed_pair M fac τ dif norm tr faith _ _ (hp 2) (hp 3) t α t0 (td.trans d1) a0 hs₁ hm₁
  have f : s₁.F=s₀.F := f₁.trans ((congrArg (support M) neg.symm).trans f₀.symm)
  have e : s₁.E=s₀.E := add_right_cancel (b := s₀.F) (by rw [← f,s₁.sum,f,s₀.sum])
  rw [e] at zle₁ vi₁ ce₁ w₁
  rw [f] at vf₁ cf₁ w₁
  rw [←neg] at tr₁
  let m₀ : Matching M s₀.E s₀.F H⁺ H⁻ := ⟨v₀,z₀,zp₀,zle₀,ze₀,vi₀,vf₀,tr₀⟩
  let m₁ : Matching M s₀.E s₀.F G⁺ H⁻ := ⟨v₁,z₁,zp₁,zle₁,ze₁,vi₁,vf₁,tr₁⟩
  have ht : τ z₀=τ z₁ := by rw [projection_trace_eq_real M τ z₀ zp₀,projection_trace_eq_real M τ z₁ zp₁,zm₀,zm₁]
  obtain ⟨T,ti,tf,_,transport,forward,backward⟩ := shift_matchings τ fac tr faith s₀.eproj s₀.fproj (CFC.posPart_nonneg G).isSelfAdjoint
    (CFC.negPart_nonneg H).isSelfAdjoint (CFC.posPart_nonneg H).isSelfAdjoint (by simpa only [e] using s₁.ePos) m₀ m₁ ht
  have FIX : s₀.E*T.val=T.val := tf ▸ T.final_mul
  have eunit : star T.val*s₀.E*T.val=s₀.E := by rw [mul_assoc,FIX]; exact ti
  obtain ⟨_,_,lo,hi,_,_,_,_⟩ := pair_relations _ _ (hp 0) (hp 1) d (t0.trans td) d1
  obtain ⟨leD,De,leY,Yf⟩ := s₀.bounds lo hi
  have leX := star_left_conjugate_le_conjugate leD T.val
  have Xe := star_left_conjugate_le_conjugate De T.val
  rw [transport,eunit] at Xe
  rw [transport,mul_smul_comm,smul_mul_assoc,eunit] at leX
  have roots : (τ s₀.E).re-(τ s₀.F).re=α := by
    have h := congrArg Complex.re (tr (star v₀.val) v₀.val)
    change (τ v₀.initial).re=(τ v₀.final).re at h
    rw [vi₀,vf₀,map_sub,Complex.sub_re,zm₀] at h; linarith
  have total := congrArg (fun x => (τ x).re) s₀.sum
  change (τ (s₀.E+s₀.F)).re=(τ 1).re at total
  rw [map_add,Complex.add_re,unit,Complex.one_re] at total
  have bf : Q 4*s₀.F=0 := by rw [f₀]; apply Subtype.ext; exact mul_support_zero _ _ (congrArg Subtype.val bz)
  have be : Q 4*s₀.E=Q 4 := by have h := congrArg (Q 4*·) s₀.sum; simpa only [mul_add,bf,add_zero,mul_one] using h
  have eb : s₀.E*Q 4=Q 4 := by simpa only [star_mul,s₀.eproj.isSelfAdjoint.star_eq,(hp 4).isSelfAdjoint.star_eq] using congrArg star be
  refine ⟨⟨s₀.E,s₀.F,s₀,s₁,rfl,rfl,e,f,e₀,f₀,neg,(hp 4).le_of_mul_eq_left s₀.eproj be,rec,m₀,m₁,zm₀,zm₁,
    by linarith only [roots,total],T,ti,tf,transport,forward,backward,⟨leD,De,leX,Xe,leY,Yf⟩,w₀,w₁,
    ⟨ce₀,cf₀⟩,⟨ce₁,cf₁⟩,inverse_pairing M τ tr _ _ _ _ eb be d (t0.trans td) ce₀,
    inverse_pairing M τ tr _ _ _ _ eb be t t0 ce₁⟩⟩

end SynchronousBinary.Six.Front
