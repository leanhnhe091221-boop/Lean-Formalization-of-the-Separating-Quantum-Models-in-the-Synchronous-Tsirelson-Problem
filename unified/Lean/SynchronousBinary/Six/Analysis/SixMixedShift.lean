import SynchronousBinary.Six.Geometry.SixCubicPath

/-! On the two mixed edges the only horizontal shift is the recovered one.
Its unspecified action at the unpaired root disappears because the first
edge weight actually vanishes on that root, even if there are more atoms at 1. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder
open scoped CStarAlgebra ComplexOrder Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
namespace Geometry
variable (G : Geometry M σ γ r d α)
abbrev w₀ := edge d (G.D+(1-G.S.E))
abbrev w := CFC.sqrt (G.S.E-G.X^2)

private lemma root_zero (d0 : 0<d) (d1 : d≤1) : 0≤G.w₀ ∧ G.m₀.root*G.w₀=0 := by
  let f := G.m₀.root; let H := G.D+(1-G.S.E)
  have hp : IsStarProjection f := G.m₀.hp
  have fe : f*G.S.E=f := (hp.le_iff_mul_eq_left G.S.eP).mp G.m₀.le
  have fd : f*G.D=f := by simpa only [star_mul,G.m₀.hp.isSelfAdjoint.star_eq,G.dp.isSelfAdjoint.star_eq] using congrArg star G.m₀.at_one
  have lo : d • (1:M.toStarSubalgebra)≤H := by
    calc _ = d • G.S.E+d • (1-G.S.E) := by rw [← smul_add,add_sub_cancel]
         _ ≤ _ := add_le_add G.dl (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 G.S.eP.one_sub.nonneg)
  have hi : H≤1 := by simpa only [H,add_sub_cancel] using add_le_add G.du (le_refl (1-G.S.E))
  obtain ⟨p,s,_⟩ := edge_readout H (G.dp.isSelfAdjoint.add G.S.eP.one_sub.isSelfAdjoint) d d d0 d0.le le_rfl lo hi
  have fh : f*H=f := by dsimp only [H]; rw [mul_add,mul_sub,mul_one,fe,sub_self,add_zero,fd]
  have z : f*(1-H^2)=0 := by rw [mul_sub,mul_one,pow_two,←mul_assoc,fh,fh,sub_self]
  have zz : f*(G.w₀*G.w₀)=0 := by change f*(edge d H*edge d H)=0; rw [←sq,s,←mul_assoc,z,zero_mul]
  refine ⟨p,(CStarRing.mul_star_self_eq_zero_iff (f*G.w₀)).mp ?_⟩
  have sw : star G.w₀=G.w₀ := p.isSelfAdjoint.star_eq
  change (f*G.w₀)*star (f*G.w₀)=0; rw [star_mul,sw,hp.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc f,zz,zero_mul]

/-- Factor a mixed block through the *actual* horizontal shift; valid both
for the ordinary and the shifted vertical inverse. -/
lemma mixed_shift (d0 : 0<d) (d1 : d≤1) (s : ℝ) {i j : M.toStarSubalgebra} (di : CornerInverse G.S.E (G.D+s • G.S.E) i d)
    (yi : CornerInverse G.S.F (G.Y+s • G.S.F) j d) : star G.W*j*G.W₀=G.w*star G.T.val*i*G.w₀ := by
  let f := G.m₀.root
  have fe := (G.m₀.hp.le_iff_mul_eq_left G.S.eP).mp G.m₀.le; have ef := (G.m₀.hp.le_iff_mul_eq_right G.S.eP).mp G.m₀.le
  have fd : f*G.D=f := by simpa only [star_mul,G.m₀.hp.isSelfAdjoint.star_eq,G.dp.isSelfAdjoint.star_eq] using congrArg star G.m₀.at_one
  have fx : f*(G.D+s • G.S.E)=(G.D+s • G.S.E)*f := by rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,fd,G.m₀.at_one,ef,fe]
  have ic := rect_inverse_transport (Rect.mk ef fe) fx di di
  have m := G.m₀.rect G.S.eP
  have step : G.m₀.v.val*(G.D+s • G.S.E)=(G.Y+s • G.S.F)*G.m₀.v.val := by rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,m.left,m.right,G.m₀.intertwine]
  have v := rect_inverse_transport m step di yi
  have z : (G.S.E-f)*i*G.w₀=i*G.w₀ := by rw [sub_mul,sub_mul,di.supported.1,←ic,mul_assoc,(G.root_zero d0 d1).2,mul_zero,sub_zero]
  calc star G.W*j*G.W₀ = G.w*(star G.m₁.v.val*(j*G.m₀.v.val))*G.w₀ := by simp only [W,W₀,star_mul,(CFC.sqrt_nonneg (G.S.E-G.X^2)).isSelfAdjoint.star_eq,mul_assoc,w,w₀]
       _ = G.w*(star G.m₁.v.val*G.m₀.v.val)*(i*G.w₀) := by rw [v]; simp only [mul_assoc]
       _ = _ := by rw [←G.backward]; simp only [mul_assoc] at z ⊢; rw [z]

/-- Sufficient phase information to remove the cyclic trace of every mixed
edge. It does not presuppose the value of any trace or score. -/
structure Phases (J : Type*) [Fintype J] where
  q : J → M.toStarSubalgebra
  proj : ∀ j,IsStarProjection (q j)
  le : ∀ j,q j≤G.S.E
  sum : ∑ j,q j=G.S.E
  base : ∀ j,Commute (q j) G.D
  bit : ∀ j,Commute (q j) G.S.B
  noLoop : ∀ j,q j*star G.T.val*q j=0

/-- Each phase diagonal of the shifted mixed block vanishes. This is an
operator identity, stronger than cancellation only after taking the trace. -/
lemma mixed_no_loop {J : Type*} [Fintype J] (ph : Phases G J) (d0 : 0<d) (d1 : d≤1) (s : ℝ) {i j : M.toStarSubalgebra}
    (di : CornerInverse G.S.E (G.D+s • G.S.E) i d) (yi : CornerInverse G.S.F (G.Y+s • G.S.F) j d) (l : J) :
    ph.q l*G.mix j*ph.q l=0 := by
  let q := ph.q l; let h := star G.W*j*G.W₀; have qp : IsStarProjection q := ph.proj l
  have eqr := (qp.le_iff_mul_eq_left G.S.eP).mp (ph.le l); have eql := (qp.le_iff_mul_eq_right G.S.eP).mp (ph.le l)
  have ce : Commute q G.S.E := eqr.trans eql.symm
  have cx : Commute q G.X := G.recursion ▸ (((ph.base l).smul_right γ).sub_right ((ph.bit l).smul_right r))
  have cw : Commute q G.w := corner_commute_sqrt ce cx
  have cw₀ : Commute q G.w₀ := ((ph.base l).add_right ((Commute.one_right _).sub_right ce)).symm.cfc_real _ |>.symm
  have ci : i*q=q*i := rect_inverse_transport (Rect.mk eql eqr) (((ph.base l).add_right (ce.smul_right s)).eq) di di
  have vanish : q*h*q=0 := by
    change q*(star G.W*j*G.W₀)*q=0; rw [G.mixed_shift d0 d1 s di yi]
    calc _ = G.w*(q*star G.T.val)*(i*(G.w₀*q)) := by simp only [←mul_assoc,cw.eq]
         _ = G.w*(q*star G.T.val*q)*(i*G.w₀) := by rw [←cw₀.eq,←mul_assoc i,ci]; simp only [mul_assoc]
         _ = _ := by rw [ph.noLoop,mul_zero,zero_mul]
  have adj : star h=star G.W₀*j*G.W := by simp only [h,star_mul,yi.positive.isSelfAdjoint.star_eq,star_star,mul_assoc]
  have v' : q*star h*q=0 := by simpa only [star_mul,qp.isSelfAdjoint.star_eq,mul_assoc,star_zero] using congrArg star vanish
  change q*(h+star G.W₀*j*G.W)*q=0; rw [←adj,mul_add,add_mul,vanish,v',add_zero]

end Geometry
end SynchronousBinary.Six.Front
