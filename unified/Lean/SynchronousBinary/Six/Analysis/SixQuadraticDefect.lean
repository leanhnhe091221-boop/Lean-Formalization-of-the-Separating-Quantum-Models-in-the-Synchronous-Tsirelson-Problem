import SynchronousBinary.Six.Clocks.SixClockGeometry

/-! The second-order coefficient is a *table constant* minus the nonnegative
Woodbury penalty. This identity concerns the edge with bias set to zero, not
the finite-t edge; the replacement is estimated independently. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}

/-- The arguments after the scalar parameters are the measured B X⁻¹, B D⁻¹,
X and B traces, respectively. The corner inverse traces by themselves are not
table entries. -/
def tabConstant (γ r d α v u bx bd x b : ℝ) := (v+u*d)*α-v*bx-u*d*bd-v^2*x+v^2*r*b+
  v^2*(1-r^2)*γ⁻¹*bd

namespace Geometry
variable (G : Geometry M σ γ r d α)
abbrev trace (_G : Geometry M σ γ r d α) := realPartTrace σ.toLinearMap

def constantTerm (v u : ℝ) := tabConstant γ r d α v u (G.trace (G.S.B*G.xi)) (G.trace (G.S.B*G.di)) (G.trace G.X) (G.trace G.S.B)

def penalty := loss G.trace G.S.E G.S.B G.D G.X γ r

lemma quadratic_value (v u κ a b : ℝ) (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r)
    (choice : u*d= -(v*(1-v))*γ⁻¹) : K₂ G.S G.yi (G.coeff v u κ a b)=
    (v*(1-v)) • (G.S.P*(G.xi-γ⁻¹ • G.di)*G.S.P) := by
  have gram := (G.gram_edge d0 d1 r0).1
  simp only [K₂,coeff,coefficients,gram₀,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul] at gram ⊢
  rw [gram,choice]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,mul_add,add_mul,sub_mul]; module

lemma trace_quadratic (tr : ∀ a b,σ (a*b)=σ (b*a)) (v u κ a b : ℝ) (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) :
    J₂ G.trace G.S G.yi G.yk (G.coeff v u κ a b)+G.trace (K₂ G.S G.yi (G.coeff v u κ a b)) =
      G.constantTerm v u - v^2*(1-r^2)*G.penalty := by
  let ρ := G.trace; let S := G.S; let cf := G.coeff v u κ a b
  have cyc (a b) : ρ (a*b)=ρ (b*a) := congrArg Complex.re (tr a b)
  have cut (P Z : M.toStarSubalgebra) (p : IsStarProjection P) : ρ (P*Z*P)=ρ (P*Z) := by rw [cyc _ P,←mul_assoc,p.isIdempotentElem.eq]
  have h (g) : gram₀ g cf.L = v^2 • gram₀ g G.W := by
    change star (v • G.W)*g*(v • G.W)=_
    simp only [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,gram₀,smul_smul,sq]
  have step : J₂ ρ S G.yi G.yk cf+ρ (K₂ S G.yi cf)=ρ cf.U+ρ (S.P*cf.M)+ρ (S.B*gram₀ G.yk cf.L) := by
    rw [K₂,cut _ _ S.pP]; simp only [J₂,mul_sub,map_add,map_sub]; ring
  obtain ⟨dtr,xtr⟩ := G.inv_traces tr d0 d1
  have pi : ρ (S.P*G.xi)=ρ G.xi-ρ (S.B*G.xi) := by change ρ ((S.E-S.B)*G.xi)=_; rw [sub_mul,(G.xInv d0 d1).supported.1,map_sub]
  have pd : ρ (S.P*G.di)=ρ G.di-ρ (S.B*G.di) := by change ρ ((S.E-S.B)*G.di)=_; rw [sub_mul,(G.dInv d0 d1).supported.1,map_sub]
  have px : ρ (S.P*G.X)=ρ G.X-ρ (S.B*G.X) := by change ρ ((S.E-S.B)*G.X)=_; rw [sub_mul,G.xr.left,map_sub]
  change ρ G.di=ρ G.yi+α at dtr; change ρ G.xi=ρ G.yi+α at xtr
  change J₂ ρ S G.yi G.yk cf+ρ (K₂ S G.yi cf)=_
  rw [step,h,(G.gram_edge d0 d1 r0).2]
  change ρ (-(v+u*d) • G.yi)+ρ (S.P*(v • G.xi+(u*d) • G.di-v^2 • G.X))+
    ρ (S.B*(v^2 • (r • S.E-G.X+(1-r^2) • G.xk))) = tabConstant γ r d α v u (ρ (S.B*G.xi)) (ρ (S.B*G.di)) (ρ G.X) (ρ S.B) - v^2*(1-r^2)*ρ (S.B*(γ⁻¹ • G.di-G.xk))
  simp only [tabConstant,mul_smul_comm,mul_add,mul_sub,map_add,map_sub,map_smul,smul_eq_mul,S.be,pi,pd,px,dtr,xtr]; ring

/-- At this point the sixth-row comparison may safely *drop* the whole
second-order defect. It need not assume that the defect divided by t tends to 0. -/
theorem second_order_penalty (tr : ∀ a b,σ (a*b)=σ (b*a)) (faith : ∀ x,σ (star x*x)=0 → x=0)
    (v u κ a b : ℝ) (hg : 1<γ) (hr : 0<r) (d0 : 0<d) (d1 : d≤1) (v0 : 0<v) (v1 : v<1)
    (choice : u*d= -(v*(1-v))*γ⁻¹) :
    let K := K₂ G.S G.yi (G.coeff v u κ a b)
    0≤K ∧ (Commute G.D G.S.B → K=0) ∧ 0≤G.penalty ∧ (G.penalty=0 ↔ Commute G.D G.S.B) ∧
    (r/(1+r*d⁻¹))*G.trace (star (G.S.P*(γ⁻¹ • G.di)*G.S.B)*(G.S.P*(γ⁻¹ • G.di)*G.S.B)) ≤ G.penalty := by
  obtain ⟨order,zero,lb,iff⟩ := level_penalty σ tr faith G.S G.D G.X G.dr G.xr G.dp G.xp hg hr d0 d1 G.dl G.xl G.recursion
  rw [G.quadratic_value v u κ a b d0 d1 hr.le choice]
  have pos : 0≤G.S.P*(G.xi-γ⁻¹ • G.di)*G.S.P := by simpa only [G.S.pP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg order G.S.P
  exact ⟨smul_nonneg (mul_nonneg v0.le (sub_nonneg.mpr v1.le)) pos, fun h => by rw [zero h,smul_zero],
    (mul_nonneg (by positivity) (Complex.nonneg_iff.mp (σ.map_nonneg (star_mul_self_nonneg _))).1).trans lb,iff,lb⟩

end Geometry
end SynchronousBinary.Six.Front
