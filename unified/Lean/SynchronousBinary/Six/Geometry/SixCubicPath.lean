import SynchronousBinary.Six.Analysis.SixCommutingClock

/-! Extract the compressed path pencil from the commuting cubic statistic.
The only residual scalars are mixed-edge traces. They are kept explicitly
until orthogonality of consecutive phases has actually been proved. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
variable {M : VonNeumannAlgebra V} {M' : VonNeumannAlgebra V'} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {μ : M'.toStarSubalgebra →ₚ[ℂ] ℂ}
variable {γ r d α : ℝ}

def cubicConstant (γ r α v κ a bx bd x b : ℝ) :=
  let total := (bx-γ⁻¹*bd)/(1-γ⁻¹)
  a*((1-α)/2)-κ*(total-α)+2*v*κ*(total-bx-x+r*b+(1-r^2)*γ⁻¹*bd)

namespace Geometry
variable (G : Geometry M σ γ r d α)
abbrev mix (g : M.toStarSubalgebra) := gram₁ g G.W G.W₀

def pathPencil (vu a b c : ℝ) := G.S.P*(a • G.S.E+b • G.D+c • G.di-vu • G.mix G.yi)*G.S.P

def pathReading (v u a b c : ℝ) := (v*u)*G.trace (G.S.P*G.mix G.yi+G.S.B*G.mix G.yk)+G.trace (G.pathPencil (v*u) a b c)⁺

private lemma mixed (g : M.toStarSubalgebra) (v u κ a b : ℝ) : let cf := G.coeff v u κ a b
    gram₁ g cf.L cf.Z=(v*u) • G.mix g+(2*v*κ) • gram₀ g G.W := by
  change gram₁ g (v • G.W) (u • G.W₀+κ • G.W)=_
  simp only [mix,gram₁,gram₀,star_add,star_smul,star_trivial,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]; module

/-- Exact cubic coefficient in the commuting case; neither cross term has been
set to zero. In particular the two-end compression is not a one-sided cut. -/
theorem cubic_path (unit : σ 1=1) (tr : ∀ x y,σ (x*y)=σ (y*x)) (faith : ∀ x,σ (star x*x)=0 → x=0)
    (hg : 1<γ) (hr : 0<r) (d0 : 0<d) (d1 : d≤1) (com : Commute G.D G.S.B) (v u κ a b c : ℝ)
    (chooseC : c=κ*(1-2*v)*γ⁻¹) :
    let τ := G.trace
    K₃ G.S G.yi (G.coeff v u κ a b)=G.pathPencil (v*u) a b c ∧
    G.cubicScore v u κ a b=cubicConstant γ r α v κ a (τ (G.S.B*G.xi)) (τ (G.S.B*G.di)) (τ G.X) (τ G.S.B)+G.pathReading v u a b c := by
  let τ := G.trace; let S := G.S; let cf := G.coeff v u κ a b
  have cyc (a b) : τ (a*b)=τ (b*a) := congrArg Complex.re (tr a b)
  have cut (Z : M.toStarSubalgebra) : τ (S.P*Z*S.P)=τ (S.P*Z) := by rw [cyc _ S.P,←mul_assoc,S.pP.isIdempotentElem.eq]
  obtain ⟨_,pz,_,iff⟩ := level_penalty σ tr faith S G.D G.X G.dr G.xr G.dp G.xp hg hr d0 d1 G.dl G.xl G.recursion
  have pzi := pz com; change S.P*(G.xi-γ⁻¹ • G.di)*S.P=0 at pzi
  have pp : S.P*G.xi*S.P=γ⁻¹ • (S.P*G.di*S.P) := by simpa only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,sub_eq_zero] using pzi
  have p : τ (S.P*G.xi)=γ⁻¹*τ (S.P*G.di) := by simpa only [cut,map_smul,smul_eq_mul] using congrArg τ pp
  have b' := iff.mpr com
  change τ (S.B*(γ⁻¹ • G.di-G.xk))=0 at b'
  have bk : τ (S.B*G.xk)=γ⁻¹*τ (S.B*G.di) := by simp only [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at b'; exact b'.symm
  obtain ⟨first,shift⟩ := G.gram_edge d0 d1 hr.le
  have K : K₃ S G.yi cf=G.pathPencil (v*u) a b c := by
    rw [K₃,G.mixed G.yi v u κ a b,first,pathPencil,chooseC]
    change S.P*(a • S.E+b • G.D-(2*v*κ) • G.X+κ • G.xi-((v*u) • G.mix G.yi+(2*v*κ) • (G.xi-G.X)))*S.P=_
    simp only [mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub,pp]; module
  refine ⟨K,?_⟩
  obtain ⟨dtr,xtr⟩ := G.inv_traces tr d0 d1
  change τ G.di = τ G.yi+α at dtr; change τ G.xi=τ G.yi+α at xtr
  have ep (z : M.toStarSubalgebra) (hz : S.E*z=z) : τ (S.P*z)=τ z-τ (S.B*z) := by change τ ((S.E-S.B)*z)=_; rw [sub_mul,hz,map_sub]
  have px := ep _ (G.xInv d0 d1).supported.1; have pd := ep _ (G.dInv d0 d1).supported.1
  rw [px,pd] at p
  have hn : 0<1-γ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg)
  have dd : (τ (S.B*G.xi)-γ⁻¹*τ (S.B*G.di))/(1-γ⁻¹)=τ G.di := (div_eq_iff hn.ne').mpr (by linarith only [p,xtr,dtr])
  have fs : τ S.F=(1-α)/2 := by
    have h := congrArg τ S.sum; rw [map_add] at h
    change (τ S.E)+(τ S.F)=(σ 1).re at h; rw [unit,Complex.one_re] at h
    have he : τ S.E=(1+α)/2 := G.eMass; linarith only [h,he]
  change J₃ τ S G.yi G.yk cf+τ (K₃ S G.yi cf)⁺=_
  rw [K]; unfold J₃ pathReading cubicConstant
  have xh := ep _ G.xr.left
  change τ (a • S.F-κ • G.yi)+τ (S.P*gram₁ G.yi cf.L cf.Z+S.B*gram₁ G.yk cf.L cf.Z)+_= _
  rw [G.mixed G.yi v u κ a b,G.mixed G.yk v u κ a b,first,shift,dd]
  have be : S.B*G.S.E=S.B := S.be
  simp only [mul_add,mul_sub,mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul,be,px,xh,bk,fs,dtr,xtr]; dsimp only [S,τ]; ring
end Geometry

theorem Rows.Observed.path_comparison {G : Geometry M σ γ r d α} {H : Geometry M' μ γ r d α} (obs : Rows.Observed G H)
    (un : σ 1=1) (un' : μ 1=1) (tr : ∀ x y,σ (x*y)=σ (y*x)) (tr' : ∀ x y,μ (x*y)=μ (y*x)) (ft : ∀ x,σ (star x*x)=0 → x=0) (ft' : ∀ x,μ (star x*x)=0 → x=0)
    (hg : 1<γ) (hr : 0<r) (d0 : 0<d) (d1 : d≤1) (cg : Commute G.D G.S.B) (ch : Commute H.D H.S.B) (v u κ a b c : ℝ) (cc : c=κ*(1-2*v)*γ⁻¹)
    (cmp : G.cubicScore v u κ a b≤H.cubicScore v u κ a b) : G.pathReading v u a b c≤H.pathReading v u a b c := by
  rw [(G.cubic_path un tr ft hg hr d0 d1 cg v u κ a b c cc).2,(H.cubic_path un' tr' ft' hg hr d0 d1 ch v u κ a b c cc).2,obs.xi,obs.di,obs.x,obs.digit] at cmp
  exact le_of_add_le_add_left cmp

end SynchronousBinary.Six.Front
