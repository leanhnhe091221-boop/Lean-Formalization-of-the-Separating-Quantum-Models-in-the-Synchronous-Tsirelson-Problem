import SynchronousBinary.Six.Analysis.SixMatchingResolvents
import SynchronousBinary.Six.Pencils.SixInversePenalty

/-! The inverse penalty in the horizontal corner. Fill both levels by the
complementary identity before applying inverse monotonicity and Woodbury. The
vertical piece cancels in the penalty; no factor of its trace is inserted. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma fill_unit {E X : A} (e : IsStarProjection E) {d : ℝ} (d0 : 0<d) (d1 : d≤1) (lo : d • E≤X) :
    algebraMap ℝ A d ≤ X+(1-E) ∧ IsUnit (X+(1-E)) := by
  have bound : algebraMap ℝ A d ≤ X+(1-E) := by
    rw [Algebra.algebraMap_eq_smul_one]
    calc d • (1:A) = d • E+d • (1-E) := by rw [←smul_add,add_sub_cancel]
         _ ≤ _ := add_le_add lo (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 e.one_sub.nonneg)
  exact ⟨bound,CStarAlgebra.isUnit_of_le _ bound (by apply IsUnit.isStrictlyPositive ((isUnit_iff_ne_zero.mpr d0.ne').map (algebraMap ℝ A)); rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg d0.le zero_le_one)⟩

omit [StarOrderedRing A] in
private lemma full_inv {E X g : A} (e : IsStarProjection E) (x : Rect E E X) {d : ℝ} (i : CornerInverse E X g d) (hu : IsUnit (X+(1-E))) :
    (X+(1-E))⁻¹ʳ = g+(1-E) := by
  have eq : (X+(1-E))*(g+(1-E))=1 := by
    simp only [add_mul,mul_add,mul_sub,sub_mul,mul_one,one_mul,i.inverse.1,x.right,i.supported.1,sub_self,add_zero,
      e.isIdempotentElem.eq]; abel
  have h := congrArg ((X+(1-E))⁻¹ʳ * ·) eq
  simpa only [←mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul,mul_one] using h.symm

def loss (τ : A →ₗ[ℝ] ℝ) (E B D X : A) (γ r : ℝ) :=
  τ (B*(γ⁻¹ • cornerInverse E D-cornerInverse E (X+r • E)))

/-- Antitonicity of the two inverses, its exact vanishing on the zero-digit
cut in the commuting case, and a quantitative obstruction to the digit commuting. -/
theorem level_penalty (σ : A →ₚ[ℂ] ℂ) (tr : ∀ a b, σ (a*b)=σ (b*a)) (faith : ∀ x,σ (star x*x)=0 → x=0)
    (S : Split A) (D X : A) (dr : Rect S.E S.E D) (xr : Rect S.E S.E X) (dp : 0≤D) (xp : 0≤X)
    {γ r d : ℝ} (hg : 1<γ) (hr : 0<r) (d0 : 0<d) (d1 : d≤1) (dl : d • S.E≤D) (xl : d • S.E≤X)
    (rec : X=γ • D-r • S.B) :
    let τ := realPartTrace σ.toLinearMap; let di := cornerInverse S.E D; let xi := cornerInverse S.E X
    0 ≤ xi-γ⁻¹ • di ∧ (Commute D S.B → S.P*(xi-γ⁻¹ • di)*S.P=0) ∧
    (r/(1+r*d⁻¹))*τ (star (S.P*(γ⁻¹ • di)*S.B)*(S.P*(γ⁻¹ • di)*S.B)) ≤ loss τ S.E S.B D X γ r ∧
    (loss τ S.E S.B D X γ r = 0 ↔ Commute D S.B) := by
  let τ := realPartTrace σ.toLinearMap
  let F := 1-S.E; let A₀ := γ • D + F; let A₁ := X + F; let A₂ := (X+r • S.E)+F
  let di := cornerInverse S.E D; let xi := cornerInverse S.E X; let k := cornerInverse S.E (X+r • S.E)
  have γ0 : 0<γ := by linarith
  have iD := cornerInverse_spec S.E D S.eP dp.isSelfAdjoint dr.left d0 d1 dl
  have iX := cornerInverse_spec S.E X S.eP xp.isSelfAdjoint xr.left d0 d1 xl
  have plus : 0≤X+r • S.E := add_nonneg xp (smul_nonneg hr.le S.eP.nonneg)
  have iK := cornerInverse_spec S.E (X+r • S.E) S.eP plus.isSelfAdjoint
    (by rw [mul_add,xr.left,mul_smul_comm,S.eP.isIdempotentElem.eq]) d0 d1 (xl.trans (le_add_of_nonneg_right (smul_nonneg hr.le S.eP.nonneg)))
  have dγ : D ≤ γ • D := by simpa only [one_smul] using smul_le_smul_of_nonneg_right hg.le dp
  have fill₀ := fill_unit S.eP d0 d1 (dl.trans dγ)
  have fill₁ := fill_unit S.eP d0 d1 xl
  have fill₂ := fill_unit S.eP d0 d1 (xl.trans (le_add_of_nonneg_right (smul_nonneg hr.le S.eP.nonneg)))
  have inv₀ : A₀⁻¹ʳ = γ⁻¹ • di+F := by
    apply full_inv S.eP (dr.smul γ) (d := d) _ fill₀.2
    exact ⟨⟨by rw [mul_smul_comm,iD.supported.1],by rw [smul_mul_assoc,iD.supported.2]⟩,
      ⟨by rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ γ0.ne',one_smul,iD.inverse.1],
       by rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ γ0.ne',one_smul,iD.inverse.2]⟩,
       smul_nonneg (inv_nonneg.mpr γ0.le) iD.positive,by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr γ0.le)]; exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hg.le)).trans iD.bound⟩
  have inv₁ : A₁⁻¹ʳ=xi+F := full_inv S.eP xr iX fill₁.2
  have inv₂ : A₂⁻¹ʳ=k+F := full_inv S.eP (xr.add ((Rect.mk S.eP.isIdempotentElem.eq S.eP.isIdempotentElem.eq).smul r)) iK fill₂.2
  have order : A₁≤A₀ := add_le_add (rec ▸ sub_le_self _ (smul_nonneg hr.le S.bP.nonneg)) le_rfl
  let U := fill₀.2.unit; let U' := fill₁.2.unit
  have p₀ : 0≤(U:A) := by rw [IsUnit.unit_spec]; exact add_nonneg (smul_nonneg γ0.le dp) S.eP.one_sub.nonneg
  have p₁ : 0≤(U':A) := by rw [IsUnit.unit_spec]; exact add_nonneg xp S.eP.one_sub.nonneg
  have ord : (U':A) ≤ U := by simpa only [U,U',IsUnit.unit_spec] using order
  have mono := CStarAlgebra.inv_le_inv p₁ ord
  change (↑U⁻¹ : A) ≤ ↑U'⁻¹ at mono
  have uu : (↑U⁻¹:A)=γ⁻¹ • di + F := by rw [← Ring.inverse_unit]; exact inv₀
  have uu' : (↑U'⁻¹:A)=xi+F := by rw [← Ring.inverse_unit]; exact inv₁
  rw [uu,uu',add_le_add_iff_right] at mono
  have ae : (U:A)+r • S.P=A₂ := by change (γ • D+F)+r • (S.E-S.B)=(X+r • S.E)+F; rw [rec]; module
  have cf : Commute S.P (U:A) ↔ Commute D S.B := by
    have df : Commute D F := (Commute.one_right D).sub_right (dr.right.trans dr.left.symm)
    have pf : Commute S.P F := (Commute.one_right S.P).sub_right (S.pe.trans S.ep.symm)
    have eq : S.P*(U:A)-(U:A)*S.P = γ • (D*S.B-S.B*D) := by
      change S.P*(γ • D+F)-(γ • D+F)*S.P=_
      rw [mul_add,add_mul,pf.eq,mul_smul_comm,smul_mul_assoc]; simp only [Split.P,mul_sub,sub_mul,dr.left,dr.right]; module
    constructor
    · intro h; have e := congrArg (γ⁻¹ • ·) eq; rw [h.eq,sub_self,smul_zero,smul_smul,inv_mul_cancel₀ γ0.ne',one_smul,eq_comm,sub_eq_zero] at e; exact e
    · intro h; apply sub_eq_zero.mp; rw [eq,h.eq,sub_self,smul_zero]
  have bound : (↑U⁻¹:A) ≤ d⁻¹ • (1:A) := by
    let w := Units.map (algebraMap ℝ A).toMonoidHom (Units.mk0 d d0.ne')
    have nz : 0≤(w:A) := by change 0≤algebraMap ℝ A d; rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg d0.le zero_le_one
    have le : (w:A)≤(U:A) := fill₀.1
    have h := CStarAlgebra.inv_le_inv nz le
    change (↑U⁻¹:A) ≤ algebraMap ℝ A d⁻¹ at h; simpa only [Algebra.algebraMap_eq_smul_one] using h
  have raw := inverse_penalty σ tr faith U p₀ S.P S.pP r d⁻¹ hr (inv_nonneg.mpr d0.le) bound
  let Dg := γ⁻¹ • di
  have fP : S.P*F=0 := by rw [mul_sub,mul_one,S.pe,sub_self]
  have fB : F*S.B=0 := by rw [sub_mul,one_mul,S.eb,sub_self]
  have pf : 1-S.P=S.B+F := by dsimp [Split.P,F]; abel
  have gE : Dg*S.E=Dg := by rw [smul_mul_assoc,iD.supported.2]
  have gF : Dg*F=0 := by rw [mul_sub,mul_one,gE,sub_self]
  have eg : S.E*Dg=Dg := by rw [mul_smul_comm,iD.supported.1]
  have ed : F*(Dg-k)=0 := by rw [sub_mul,one_mul,mul_sub,eg,iK.supported.1,sub_self]
  have T : S.P*(↑U⁻¹:A)*(1-S.P) = S.P*Dg*S.B := by
    have e : S.P*(↑U⁻¹:A)=S.P*Dg := by rw [uu,mul_add,fP,add_zero]
    rw [e,pf,mul_add,mul_assoc S.P Dg F,gF,mul_zero,add_zero]
  have val : (σ ((1-S.P)*((↑U⁻¹:A)-((U:A)+r • S.P)⁻¹ʳ))).re = loss τ S.E S.B D X γ r := by
    rw [uu,ae,inv₂,add_sub_add_right_eq_sub,pf,add_mul,ed,add_zero]; rfl
  dsimp only at raw ⊢
  rw [val,T,cf] at raw
  refine ⟨sub_nonneg.mpr mono, ?_,raw⟩
  intro comm
  have left : A₁*S.P=A₀*S.P := by change (X+F)*S.P=(γ • D+F)*S.P; rw [rec]; simp only [add_mul,sub_mul,smul_mul_assoc,S.bp,smul_zero,sub_zero]
  have c0 : Commute S.P A₀ := cf.mpr comm
  have c : Commute S.P A₀⁻¹ʳ := commute_inv_of_commute fill₀.2 c0
  have eqp : A₁⁻¹ʳ*S.P=A₀⁻¹ʳ*S.P := by
    calc _ = A₁⁻¹ʳ*S.P*(A₀*A₀⁻¹ʳ) := by rw [Ring.mul_inverse_cancel _ fill₀.2,mul_one]
         _ = A₁⁻¹ʳ*(A₁*S.P)*A₀⁻¹ʳ := by rw [left,←c0.eq]; simp only [mul_assoc]
         _ = S.P*A₀⁻¹ʳ := by rw [←mul_assoc A₁⁻¹ʳ,Ring.inverse_mul_cancel _ fill₁.2,one_mul]
         _ = _ := c.eq
  rw [inv₁,inv₀,add_mul,add_mul,add_left_inj] at eqp
  rw [mul_assoc,sub_mul,eqp,sub_self,mul_zero]

end SynchronousBinary.Six.Front
