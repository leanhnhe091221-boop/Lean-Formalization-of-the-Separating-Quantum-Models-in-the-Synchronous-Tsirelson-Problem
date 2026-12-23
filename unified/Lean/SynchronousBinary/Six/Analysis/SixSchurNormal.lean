import SynchronousBinary.Six.Geometry.SixCubicConjugation
import SynchronousBinary.Shared.Projections.ProjectionCornerPositivePart

/-! Cubic Schur normal form for a positive block, a negative block, and a zero
block. The estimate is uniform across tracial models. No spectral gap at zero
is required of the effective field in the last block. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Front
open UnitaryConjugation FiniteSpectral
open scoped CStarAlgebra ComplexOrder
variable {A : Type*} [CStarAlgebra A]

private lemma flip {E F x : A} (sum : E+F=1) (e : E*x=x*F) : F*x=x*E := by
  have f : F=1-E := by rw [←sum]; abel
  rw [f] at e ⊢; rw [mul_sub,mul_one] at e; rw [sub_mul,one_mul,e]; abel

private lemma even_bracket {E F a b : A} (sum : E+F=1) (oa : E*a=a*F) (ob : E*b=b*F) : Commute E (bracket a b) := by
  change E*(a*b-b*a)=(a*b-b*a)*E
  rw [mul_sub,sub_mul,←mul_assoc E a b,oa,mul_assoc,flip sum ob,←mul_assoc E b a,ob,mul_assoc,flip sum oa]; simp only [mul_assoc]
private lemma odd_bracket {E F a b : A} (sum : E+F=1) (oa : E*a=a*F) (cb : Commute E b) : E*bracket a b=bracket a b*F := by
  have bf := ((Commute.one_left b).sub_left cb).eq
  rw [show 1-E=F by rw [←sum]; abel] at bf
  unfold bracket; rw [mul_sub,sub_mul,←mul_assoc E a,oa,mul_assoc,bf,←mul_assoc E b,cb.eq,mul_assoc,oa]; simp only [mul_assoc]

private lemma sandwich_le {a b : A} (ha : IsStarProjection a) (hb : IsStarProjection b) (x : A) : ‖a*x*b‖ ≤ ‖x‖ :=
  calc _ ≤ (‖a‖*‖x‖)*‖b‖ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
       _ ≤ (1*‖x‖)*1 := mul_le_mul (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ ha) (norm_nonneg _))
              (IsStarProjection.norm_le _ hb) (norm_nonneg _) (by positivity)
       _ = _ := by ring

private lemma odd_corners {E F x : A} (sum : E+F=1) (ef : E*F=0) (fe : F*E=0) (ox : E*x=x*F) : E*x*E=0 ∧ F*x*F=0 := by
  constructor
  · rw [ox,mul_assoc,fe,mul_zero]
  · rw [flip sum ox,mul_assoc,ef,mul_zero]

def evenBound (K O D : A) := ‖D‖+‖K‖*‖O‖
def oddBound (K O D : A) := 2*‖K‖*‖D‖ + (4/3:ℝ)*‖K‖^2*‖O‖
def schurError (K O D : A) (d r : ℝ) :=
  16*‖K‖^3*‖O‖ + 4*‖K‖^2*‖D‖ + 2*oddBound K O D^2/d + 2*evenBound K O D^2/r

lemma schur_bounds (K O D : A) : ‖D+quadTerm K O‖ ≤ evenBound K O D ∧ ‖oddTerm K O D‖ ≤ oddBound K O D := by
  have A := commutator_norm_le K O
  change ‖bracket K O‖ ≤ _ at A
  have B := commutator_norm_le K (bracket K O)
  have C := commutator_norm_le K D
  constructor
  · apply (norm_add_le ..).trans; unfold quadTerm evenBound; rw [norm_smul]; norm_num; linarith
  · apply (norm_add_le ..).trans; unfold oddBound bracket; rw [norm_smul]; norm_num
    unfold bracket at B A
    have h := mul_le_mul_of_nonneg_left A (by positivity : 0≤2*‖K‖)
    linarith only [B,C,h]

/-- Positive high block: the odd remainder does not change either diagonal
compression. Its contribution is bounded by its squared norm divided by d/2. -/
private theorem schur_high {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (E F H D S : M.toStarSubalgebra) (he : IsStarProjection E) (hf : IsStarProjection F) (sum : E+F=1)
    (eH : Commute E H) (eD : Commute E D) (oS : E*S=S*F)
    (sh : IsSelfAdjoint H) (sd : IsSelfAdjoint D) (ss : IsSelfAdjoint S) {d : ℝ} (d0 : 0<d)
    (gap : d • F ≤ F*H*F) (small : ‖D‖ ≤ d/2) :
    |(τ (H+D+S)⁺).re - ((τ (E*(H+D)*E)⁺).re + (τ (F*(H+D)*F)).re)| ≤ 2*‖S‖^2/d := by
  have cf : F=1-E := by rw [←sum]; abel
  have ef : E*F=0 := cf ▸ he.mul_one_sub_self
  have fe : F*E=0 := cf ▸ he.one_sub_mul_self
  obtain ⟨oE,oF⟩ := odd_corners sum ef fe oS
  have e0 : E*(H+D+S)*E=E*(H+D)*E := by rw [mul_add,add_mul,oE,add_zero]
  have f0 : F*(H+D+S)*F=F*(H+D)*F := by rw [mul_add,add_mul,oF,add_zero]
  have cross : F*(H+D+S)*E=F*S*E := by rw [mul_add,add_mul,mul_assoc F (H+D),←(eH.add_right eD).eq,←mul_assoc,fe,zero_mul,zero_add]
  have g : (d/2) • F ≤ F*(H+D+S)*F := by
    rw [f0,mul_add,add_mul]
    apply (le_trans _ (add_le_add gap (compression_norm_order F D hf sd).1))
    rw [←add_smul]; apply smul_le_smul_of_nonneg_right _ hf.nonneg; linarith
  obtain ⟨lo,hi⟩ := discard_positive_block M τ unit tr E F _ he hf sum ((sh.add sd).add ss) (by positivity : 0<d/2) g
  rw [f0,e0] at lo hi; rw [cross] at hi
  have n := pow_le_pow_left₀ (norm_nonneg _) (sandwich_le hf he S) 2
  rw [show (τ (H+D+S)⁺).re - ((τ (E*(H+D)*E)⁺).re+(τ (F*(H+D)*F)).re) =
      (τ (H+D+S)⁺).re-(τ (E*(H+D)*E)⁺).re-(τ (F*(H+D)*F)).re by ring,abs_of_nonneg lo]
  exact hi.trans ((div_le_div_of_nonneg_right n (by positivity : 0≤d/2)).trans_eq (by ring))

/-- Remove the negative B block inside the horizontal block. The nonnegative
unit for this argument is the full-space unit, so the estimate also applies
when the horizontal/zero subspace has trace zero. -/
private theorem schur_low {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (E B H D : M.toStarSubalgebra) (he : IsStarProjection E) (hb : IsStarProjection B) (le : B≤E)
    (sd : IsSelfAdjoint D) {r : ℝ} (r0 : 0<r) (base : E*H*E=(-r) • B) (small : ‖D‖ ≤ r/2) :
    |(τ (E*(H+D)*E)⁺).re-(τ ((E-B)*D*(E-B))⁺).re| ≤ 2*‖D‖^2/r := by
  let P := E-B
  have be := (hb.le_iff_mul_eq_left he).mp le
  have eb := (hb.le_iff_mul_eq_right he).mp le
  have pp : IsStarProjection P := hb.sub_of_mul_eq_right he eb
  have e1 : (1-B)*E=P := by rw [sub_mul,one_mul,be]
  have e2 : E*(1-B)=P := by rw [mul_sub,mul_one,eb]
  let L := (-r) • B + E*D*E
  have self : IsSelfAdjoint L := ((IsSelfAdjoint.all _).smul hb.isSelfAdjoint).add (by
    change star (E*D*E)=_; rw [star_mul,star_mul,he.isSelfAdjoint.star_eq,sd.star_eq,mul_assoc])
  have eq : E*(H+D)*E=L := by rw [mul_add,add_mul,base]
  have comp (p q : M.toStarSubalgebra) : p*(E*D*E)*q=(p*E)*D*(E*q) := by simp only [mul_assoc]
  have hi : B*L*B=(-r) • B + B*D*B := by
    dsimp only [L]; rw [mul_add,add_mul,comp,be,eb,mul_smul_comm,hb.isIdempotentElem.eq,smul_mul_assoc,hb.isIdempotentElem.eq]
  have lo : (1-B)*L*(1-B)=P*D*P := by
    dsimp only [L]; rw [mul_add,add_mul,comp,e1,e2,mul_smul_comm,hb.one_sub_mul_self,smul_zero,zero_mul,zero_add]
  have cross : B*L*(1-B)=B*D*P := by
    dsimp only [L]; rw [mul_add,add_mul,comp,be,e2,mul_smul_comm,hb.isIdempotentElem.eq,smul_mul_assoc,hb.mul_one_sub_self,smul_zero,zero_add]
  have u : B*L*B ≤ -(r/2) • B := by
    rw [hi]; apply (add_le_add le_rfl (compression_norm_order B D hb sd).2).trans
    rw [←add_smul]; apply smul_le_smul_of_nonneg_right _ hb.nonneg; linarith
  obtain ⟨l,h⟩ := discard_negative_block M τ unit tr _ _ L hb.one_sub hb (sub_add_cancel ..) self (by positivity : 0<r/2) u
  rw [lo] at l h; rw [cross] at h; rw [eq,abs_of_nonneg l]
  exact h.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (sandwich_le hb pp D) 2) (by positivity : 0≤r/2)).trans_eq (by ring))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem trace_schur_normal (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (E F B K H O D : M.toStarSubalgebra) (he : IsStarProjection E) (hf : IsStarProjection F) (hb : IsStarProjection B)
    (sum : E+F=1) (bE : B≤E) (eH : Commute E H) (eD : Commute E D) (oK : E*K=K*F) (oO : E*O=O*F)
    (sk : star K= -K) (sh : IsSelfAdjoint H) (so : IsSelfAdjoint O) (sd : IsSelfAdjoint D) (key : bracket K H= -O)
    {d r : ℝ} (d0 : 0<d) (r0 : 0<r) (pos : d • F ≤ F*H*F) (neg : E*H*E=(-r) • B)
    (smd : evenBound K O D ≤ d/2) (smr : evenBound K O D ≤ r/2) :
    let Q := D+quadTerm K O
    |(τ (H+D+O)⁺).re - ((τ (F*(H+Q)*F)).re + (τ ((E-B)*Q*(E-B))⁺).re)| ≤ schurError K O D d r := by
  let Q := D+quadTerm K O; let N := oddTerm K O D
  have sC := commutator_selfAdjoint K O sk so
  have sq : IsSelfAdjoint Q := sd.add ((IsSelfAdjoint.all _).smul sC)
  have sn : IsSelfAdjoint N := (commutator_selfAdjoint _ _ sk sd).add ((IsSelfAdjoint.all _).smul (commutator_selfAdjoint _ _ sk sC))
  have c := even_bracket sum oK oO
  have eQ : Commute E Q := eD.add_right (c.smul_right _)
  have oN : E*N=N*F := by unfold N oddTerm; rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,odd_bracket sum oK eD,odd_bracket sum oK c]
  obtain ⟨boundQ,boundN⟩ := schur_bounds K O D
  have step₁ := cubic_normal_trace M τ unit tr K H O D sk sh so sd key
  have step₂ := schur_high M τ unit tr E F H Q N he hf sum eH eQ oN sh sq sn d0 pos (boundQ.trans smd)
  have step₃ := schur_low M τ unit tr E B H Q he hb bE sq r0 neg (boundQ.trans smr)
  rw [add_assoc H D (quadTerm K O)] at step₁
  change |(τ (H+D+O)⁺).re - (τ (H+Q+N)⁺).re| ≤ _ at step₁
  change |(τ (H+D+O)⁺).re - ((τ (F*(H+Q)*F)).re + (τ ((E-B)*Q*(E-B))⁺).re)| ≤ _
  have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) boundN 2) (by norm_num : (0:ℝ)≤2)) d0.le
  have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) boundQ 2) (by norm_num : (0:ℝ)≤2)) r0.le
  unfold schurError
  apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp step₁).1,(abs_le.mp step₁).2,(abs_le.mp step₂).1,(abs_le.mp step₂).2,(abs_le.mp step₃).1,(abs_le.mp step₃).2,a,b]

end SynchronousBinary.Six.Front
