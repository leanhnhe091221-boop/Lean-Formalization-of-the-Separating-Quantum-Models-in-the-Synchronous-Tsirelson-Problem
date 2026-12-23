import SynchronousBinary.Six.Geometry.SixEdgeReplacement
import SynchronousBinary.Six.Analysis.SixMeasuredBaseline

/-! Finite-scale comparison of the ideal cubic scores. The negative second-order
term is retained, not assumed to be little-o of the third-order scale. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Front
open TracialPositivePart
open scoped CStarAlgebra ComplexOrder
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
variable {M : VonNeumannAlgebra V} {M' : VonNeumannAlgebra V'} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {μ : M'.toStarSubalgebra →ₚ[ℂ] ℂ}
variable {γ r d t α v u κ a b : ℝ}

/-- The actual (scale-independent) cubic statistic attached to a geometry. -/
def Geometry.cubicScore (G : Geometry M σ γ r d α) (v u κ a b : ℝ) :=
  let c := G.coeff v u κ a b
  J₃ G.trace G.S G.yi G.yk c+G.trace (K₃ G.S G.yi c)⁺

lemma Geometry.cubic_sa (G : Geometry M σ γ r d α) (d0 : 0<d) (d1 : d≤1) (v u κ a b : ℝ) :
    IsSelfAdjoint (K₃ G.S G.yi (G.coeff v u κ a b)) := by
  let cf := G.coeff v u κ a b
  have sy := (G.yInv d0 d1).positive.isSelfAdjoint
  have sn : IsSelfAdjoint cf.N := (((((IsSelfAdjoint.all a).smul G.S.eP.isSelfAdjoint).add ((IsSelfAdjoint.all b).smul G.dp.isSelfAdjoint)).sub
    ((IsSelfAdjoint.all _).smul G.xp.isSelfAdjoint)).add ((IsSelfAdjoint.all _).smul (G.xInv d0 d1).positive.isSelfAdjoint))
  have sc : IsSelfAdjoint (gram₁ G.yi cf.L cf.Z) := by
    change star (star cf.L*G.yi*cf.Z+star cf.Z*G.yi*cf.L)=star cf.L*G.yi*cf.Z+star cf.Z*G.yi*cf.L
    simp only [star_add,star_mul,sy.star_eq,star_star,mul_assoc]; exact add_comm ..
  change star (G.S.P*(cf.N-gram₁ G.yi cf.L cf.Z)*G.S.P)=G.S.P*(cf.N-gram₁ G.yi cf.L cf.Z)*G.S.P
  simp only [star_mul,G.S.pP.isSelfAdjoint.star_eq,(sn.sub sc).star_eq,mul_assoc]

private lemma projected_sum (tr : ∀ x y,σ (x*y)=σ (y*x)) (x y : M.toStarSubalgebra) (px : 0≤x) (sy : IsSelfAdjoint y) (t0 : 0≤t) :
    let ρ := realPartTrace σ.toLinearMap
    ρ (x+t • y)⁺≤ρ x+t*ρ y⁺ := by
  let ρ := realPartTrace σ.toLinearMap
  obtain ⟨P,p,e,_⟩ := positive_part_trace_maximum M σ tr _ (px.isSelfAdjoint.add ((IsSelfAdjoint.all t).smul sy))
  change ρ (x+t • y)⁺≤_
  rw [←e,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  exact add_le_add (projection_pairing_le σ tr P x p px) (mul_le_mul_of_nonneg_left (projection_pairing_le_posPart σ tr P y p sy) t0)

namespace Rows
variable (R : Rows M σ γ r d t α)
/-- A uniform one-sided approximation, with the reverse estimate for commuting
source digits. Constants, signs and powers of t are the same on both sides. -/
theorem scale_bounds (unit : σ 1=1) (tr : ∀ x y,σ (x*y)=σ (y*x)) (faith : ∀ x,σ (star x*x)=0 → x=0)
    (hg : 1<γ) (hr : 0<r) (t0 : 0<t) (td : t<d) (d1 : d<1) (v0 : 0<v) (v1 : v<1)
    (choice : u*d= -(v*(1-v))*γ⁻¹) (sd : eBound d (frameBound d v u κ a b)*t^2≤d/2) (sr : eBound d (frameBound d v u κ a b)*t^2≤r/2) :
    let G := R.geometry; let base := G.trace G.Y+t^2*(G.constantTerm v u-v^2*(1-r^2)*G.penalty)+t^3*G.cubicScore v u κ a b
    let err := replacementBound d v u κ a b r*t^4
    R.reading v u κ a b≤base+err ∧ (Commute G.D G.S.B → base-err≤R.reading v u κ a b) := by
  let G := R.geometry; let τ := G.trace; let c := G.coeff v u κ a b
  let q := K₂ G.S G.yi c; let w := K₃ G.S G.yi c
  let j := J₂ τ G.S G.yi G.yk c; let k := J₃ τ G.S G.yi G.yk c
  let err := replacementBound d v u κ a b r*t^4
  have e := ideal_trace_expansion unit tr R.Q R.proj γ r d t α v u κ a b hr t0 td d1 R.frame R.affine sd sr
  change |R.reading v u κ a b-(τ G.Y+t^2*j+t^3*k+t^2*τ (q+t • w)⁺)|≤err at e
  obtain ⟨lo,hi⟩ := abs_le.mp e
  have quad := G.trace_quadratic tr v u κ a b (t0.trans td) d1.le hr.le
  change j+τ q=G.constantTerm v u-v^2*(1-r^2)*G.penalty at quad
  obtain ⟨qp,qz,_⟩ := G.second_order_penalty tr faith v u κ a b hg hr (t0.trans td) d1.le v0 v1 choice
  change 0≤q at qp; change Commute G.D G.S.B → q=0 at qz
  have sum := projected_sum tr q w qp (G.cubic_sa (t0.trans td) d1.le v u κ a b) t0.le
  change τ (q+t • w)⁺≤τ q+t*τ w⁺ at sum
  have up := mul_le_mul_of_nonneg_left sum (sq_nonneg t)
  change R.reading v u κ a b≤τ G.Y+t^2*(_-_)+t^3*(k+τ w⁺)+err ∧ (Commute G.D G.S.B → τ G.Y+t^2*(_-_)+t^3*(k+τ w⁺)-err≤R.reading v u κ a b)
  rw [←quad]; constructor
  · linarith only [hi,up]
  · intro cm; rw [qz cm,map_zero,add_zero]; rw [qz cm,zero_add,CFC.posPart_smul_of_nonneg t0.le,map_smul,smul_eq_mul] at lo
    linarith only [lo]

/-- Comparing the *same* realizations for their measured pencil and their
five-row Gram table gives a single inequality on the limiting coefficients. -/
theorem tested_defect (S : Rows M' μ γ r d t α) (unit : σ 1=1) (ut : μ 1=1)
    (tr : ∀ x y,σ (x*y)=σ (y*x)) (tr' : ∀ x y,μ (x*y)=μ (y*x)) (faith : ∀ x,σ (star x*x)=0 → x=0) (ft : ∀ x,μ (star x*x)=0 → x=0)
    (matchQ : ∀ i j,σ (R.Q i*R.Q j)=μ (S.Q i*S.Q j)) (test : R.reading v u κ a b≤S.reading v u κ a b)
    (com : Commute R.geometry.D R.geometry.S.B) (hg : 1<γ) (hr : 0<r) (t0 : 0<t) (td : t<d) (d1 : d<1)
    (v0 : 0<v) (v1 : v<1) (choice : u*d= -(v*(1-v))*γ⁻¹) (sd : eBound d (frameBound d v u κ a b)*t^2≤d/2) (sr : eBound d (frameBound d v u κ a b)*t^2≤r/2) :
    v^2*(1-r^2)*S.geometry.penalty ≤ t*(S.geometry.cubicScore v u κ a b-R.geometry.cubicScore v u κ a b)+2*replacementBound d v u κ a b r*t^2 := by
  have low := (R.scale_bounds unit tr faith hg hr t0 td d1 v0 v1 choice sd sr).2 com
  have high := (S.scale_bounds ut tr' ft hg hr t0 td d1 v0 v1 choice sd sr).1
  obtain ⟨eqy,eqc⟩ := R.matched_baseline S tr tr' (unit.trans ut.symm) matchQ t0 td d1 v u
  have z := (R.geometry.second_order_penalty tr faith v u κ a b hg hr (t0.trans td) d1.le v0 v1 choice).2.2.2.1.mpr com

  rw [z,mul_zero,sub_zero,eqy,eqc] at low
  apply le_of_mul_le_mul_left (a := t^2) _ (sq_pos_of_pos t0)
  linarith only [low.trans (test.trans high)]
end Rows
end SynchronousBinary.Six.Front
