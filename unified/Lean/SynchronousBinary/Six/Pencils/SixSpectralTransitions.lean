import SynchronousBinary.Six.Analysis.SixReachablePhases

/-! Finite spectral rows in one fixed corner. Two consecutive rows give a
transport table of actual projections. This does not form a joint spectral
resolution of three (or more) consecutive rows. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Six.Flow
open Finset Front VonNeumannOrder ProjectionDifference
open scoped CStarAlgebra Classical
variable {A : Type*} [CStarAlgebra A]

/-- Finite, distinct real eigenvalues, with zero removed. The identity of
this corner may be a proper projection in the ambient algebra. -/
structure Row (u X : A) where
  sites : Finset ℝ
  block : ℝ → A
  occupied : ∀ a,a∈sites ↔ block a≠0
  proj : ∀ a,IsStarProjection (block a)
  orth : ∀ {a b},a≠b → block a*block b=0
  sum : ∑ a∈sites,block a=u
  eigen : ∀ a,X*block a=a • block a

namespace Row
variable {u X Y B : A} (p : Row u X) (q : Row u Y)
lemma left (a : ℝ) : u*p.block a=p.block a := by
  by_cases h : a∈p.sites
  · conv_lhs => lhs; rw [←p.sum]
    rw [sum_mul,sum_eq_single a]
    · exact (p.proj a).isIdempotentElem.eq
    · exact fun i _ ne=>p.orth ne
    · exact fun n=>(n h).elim
  · have z : p.block a=0 := by_contra fun ne=>h ((p.occupied a).mpr ne)
    rw [z,mul_zero]
lemma right (hu : IsSelfAdjoint u) (a : ℝ) : p.block a*u=p.block a := by simpa only [star_mul,hu.star_eq,(p.proj a).isSelfAdjoint.star_eq] using congrArg star (p.left a)
lemma expansion (fix : X*u=X) : X=∑ a∈p.sites,a • p.block a := by
  calc X = X*(∑ a∈p.sites,p.block a) := by rw [p.sum,fix]
       _ = _ := by rw [mul_sum]; exact sum_congr rfl (fun i _=>p.eigen i)

/-- Commutation with the level implies commutation with each full eigenprojection. -/
lemma reduces {Z : A} (sa : IsSelfAdjoint X) (sz : IsSelfAdjoint Z) (_hu : IsSelfAdjoint u) (zu : Z*u=Z) (xz : Commute X Z) (a : ℝ) : Commute (p.block a) Z := by
  have cut (b : ℝ) (ne : a≠b) : p.block a*(Z*p.block b)=0 :=
    distinct_eigen_orth sa (p.proj a).isSelfAdjoint (p.eigen a) (by rw [←mul_assoc,xz.eq,mul_assoc,p.eigen,mul_smul_comm]) ne
  by_cases h : a∈p.sites
  · have e : p.block a*Z*p.block a=p.block a*Z := by
      calc _ = (p.block a*Z)*(∑ b∈p.sites,p.block b) := by
             rw [mul_sum,sum_eq_single a]
             · intro b _ ne; rw [mul_assoc,cut b ne.symm]
             · exact fun n=>(n h).elim
           _ = _ := by rw [p.sum,mul_assoc,zu]
    have adj := congrArg star e
    simp only [star_mul,(p.proj a).isSelfAdjoint.star_eq,sz.star_eq,←mul_assoc] at adj
    exact e.symm.trans adj
  · have z : p.block a=0 := by_contra fun ne=>h ((p.occupied a).mpr ne)
    rw [z]; exact Commute.zero_left _

/-- The two-point row. The column trace is not used for the anticommutator
argument; the actual binary projection is an eigenoperator on every edge. -/
structure Transition (p : Row u X) (q : Row u Y) (B : A) (γ r : ℝ) : Prop where
  commute : ∀ s t,Commute (p.block s) (q.block t)
  bit : ∀ s t,p.block s*q.block t≠0 → (Y* (p.block s*q.block t)=t • (p.block s*q.block t)) ∧
      (B*(p.block s*q.block t)=0 ∧ t=γ*s ∨ B*(p.block s*q.block t)=p.block s*q.block t ∧ t=γ*s-r)

lemma transition (hu : IsSelfAdjoint u) (sx : IsSelfAdjoint X) (sy : IsSelfAdjoint Y) (hb : IsStarProjection B)
    (bu : B*u=B) (com : Commute X B) {γ r : ℝ} (rn : r≠0) (rec : Y=γ • X-r • B) : Transition p q B γ r := by
  have pb := p.reduces sx hb.isSelfAdjoint hu bu com
  have cx (a) : Commute (p.block a) X := by
    have e := congrArg star (p.eigen a); simp only [star_mul,(p.proj a).isSelfAdjoint.star_eq,sx.star_eq,star_smul,star_trivial] at e
    exact e.trans (p.eigen a).symm
  have py (a) : Commute (p.block a) Y := rec ▸ (((cx a).smul_right γ).sub_right ((pb a).smul_right r))
  have pq (a b) := (q.reduces sy (p.proj a).isSelfAdjoint hu (p.right hu a) (py a).symm b).symm
  refine ⟨pq,?_⟩; intro s t ne
  let Q := p.block s*q.block t
  have xy : X*Q=s • Q := by change X*(p.block s*q.block t)=_; rw [←mul_assoc,p.eigen,smul_mul_assoc]
  have yy : Y*Q=t • Q := by change Y*(p.block s*q.block t)=_; rw [←mul_assoc,←(py s).eq,mul_assoc,q.eigen,mul_smul_comm]
  have bq : B*Q=((γ*s-t)/r) • Q := by
    rw [rec,sub_mul,smul_mul_assoc,smul_mul_assoc,xy,smul_smul] at yy
    have e := congrArg (r⁻¹ • ·) (sub_eq_iff_eq_add.mp yy)
    simp only [smul_add,smul_smul,inv_mul_cancel₀ rn,one_smul] at e
    rw [div_eq_inv_mul,mul_sub,sub_smul]; exact (eq_sub_of_add_eq (by rw [add_comm]; exact e.symm))
  let k := (γ*s-t)/r
  have idem : k^2 • Q=k • Q := by calc _ = B*(B*Q) := by rw [bq,mul_smul_comm,bq,smul_smul,sq]
                                      _ = B*Q := by rw [←mul_assoc,hb.isIdempotentElem.eq]
                                      _ = _ := bq
  have z : k^2-k=0 := (smul_eq_zero.mp (by rw [sub_smul,idem,sub_self] : (k^2-k) • Q=0)).resolve_right ne
  have split : k=0 ∨ k=1 := by
    have e : k*(k-1)=0 := by linarith
    exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp
  refine ⟨yy,?_⟩; rcases split with h|h
  · left; exact ⟨by change B*Q=0; rw [show B*Q=k • Q from bq,h,zero_smul],by have := (div_eq_zero_iff.mp h).resolve_right rn; linarith⟩
  · right; exact ⟨by change B*Q=Q; rw [show B*Q=k • Q from bq,h,one_smul],by have e := (div_eq_iff rn).mp h; linarith⟩

namespace Transition
variable {p q} {γ r : ℝ} (H : Transition p q B γ r)
def edge (p : Row u X) (q : Row u Y) (s t : ℝ) := p.block s*q.block t
include H in
lemma projection (s t : ℝ) : IsStarProjection (edge p q s t) := proj_prod (p.proj s) (q.proj t) (H.commute s t)
lemma row_sum (pu : IsSelfAdjoint u) (s : ℝ) : ∑ t∈q.sites,edge p q s t=p.block s := by simp only [edge,←mul_sum,q.sum,p.right pu]
lemma col_sum (t : ℝ) : ∑ s∈p.sites,edge p q s t=q.block t := by simp only [edge,←sum_mul,p.sum,q.left]
include H in
lemma bit_sum (bu : B*u=B) (hu : IsSelfAdjoint u) (rn : r≠0) :
    B=∑ s∈p.sites,∑ t∈q.sites,if t=γ*s-r then edge p q s t else 0 := by
  calc B = ∑ s∈p.sites,∑ t∈q.sites,B*edge p q s t := by
         have rows (s : ℝ) : ∑ t∈q.sites,B*edge p q s t=B*p.block s := by rw [←mul_sum,show ∑ t∈q.sites,edge p q s t=p.block s from row_sum (p := p) (q := q) hu s]
         simp only [rows,←mul_sum,p.sum,bu]
       _ = _ := by
         apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _
         by_cases e : edge p q s t=0; · simp [e]
         rcases (H.bit s t e).2 with ⟨z,v⟩|⟨o,v⟩
         · rw [if_neg (by intro h; apply rn; linarith : t≠γ*s-r)]; exact z
         · rw [if_pos v]; exact o
end Transition
end Row
end SynchronousBinary.Six.Flow
