import SynchronousBinary.Six.Analysis.SixScalarSectors

/-! Exact scalar trace on deleting a single specified site, valid also for
a split next to a wall (one of the two resulting intervals may be empty). -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.Sectors
open Finset Matrix Real MatrixAnalysis BlockTrace Walls
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {m : ℕ}
def singleWall (i : Fin m) (θ : ℝ) := let P := Matrix.diagonal (fun j : Fin m=>if j=i then (0:ℂ) else 1); P*hamiltonian m θ*P
private lemma free_entry (θ : ℝ) (i j : Fin m) : hamiltonian m θ i j=(if i.val+1=j.val then 1 else 0)+(if j.val+1=i.val then 1 else 0)-(if i=j then ((2*cos θ:ℝ):ℂ) else 0) := by
  simp only [hamiltonian,Matrix.add_apply,Matrix.sub_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,up,apply_ite star,star_one,star_zero,Matrix.smul_apply,Matrix.one_apply]; split_ifs <;> simp
private lemma cut_entry (k i j : Fin m) (θ : ℝ) : singleWall k θ i j=if i=k ∨ j=k then 0 else hamiltonian m θ i j := by
  rw [singleWall,Matrix.mul_diagonal,Matrix.diagonal_mul]; split_ifs <;> simp_all
lemma cut_sa (k : Fin m) (θ : ℝ) : IsSelfAdjoint (singleWall k θ) := by
  let P := Matrix.diagonal (fun j : Fin m=>if j=k then (0:ℂ) else 1); have self : star P=P := by change Pᴴ=P; apply Matrix.ext; intro i j; simp only [P,Matrix.conjTranspose_apply,Matrix.diagonal_apply]; by_cases e : i=j <;> by_cases a : i=k <;> by_cases b : j=k <;> simp_all [eq_comm]
  change star (P*hamiltonian m θ*P)=_; rw [star_mul,star_mul,self,(WallRemoval.free_sa _ _).star_eq,←mul_assoc]; rfl

def reState : ℂ →L[ℝ] ℝ := Complex.reCLM
private lemma scalar_score (m : ℕ) (x : CMatrix m) (sa : IsSelfAdjoint x) : arrayScore reState.toLinearMap x=x⁺.trace.re := by
  let Φ : CMatrix m ≃⋆ₐ[ℂ] Block (Fin m) ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  have h := pos_natural Φ.toNonUnitalStarAlgHom x sa; change Φ x⁺=(Φ x)⁺ at h
  change (∑ k,(Φ.symm (Φ x)⁺ k k).re)=_; rw [←h,Φ.symm_apply_apply,Matrix.trace,Complex.re_sum]; rfl

private def twoLen (k : Fin m) : Bool→ℕ | false=>k.val | true=>m-1-k.val
private def twoSite (k : Fin m) : ∀ l : Bool,Fin (twoLen k l)→Fin m
  | false,i=>⟨i.val,by have e := i.isLt; change i.val<k.val at e; omega⟩
  | true,i=>⟨k.val+1+i.val,by have e := i.isLt; change i.val<m-1-k.val at e; omega⟩

lemma singleWall_trace (k : Fin m) (θ : ℝ) : (singleWall k θ)⁺.trace.re=wall (k.val+1) θ+wall (m-k.val) θ := by
  let n := twoLen k; let t := twoSite k
  let C : CutFamily Bool (fun b=>Fin (n b)) (Fin m) := {
    place:=t
    inj:=by intro b i j eq; cases b <;> apply Fin.ext <;> have e := congrArg Fin.val eq <;> dsimp only [t,twoSite] at e <;> omega
    disjoint:=by intro a b ne i j eq; cases a <;> cases b <;> try exact ne rfl
                 all_goals have e := congrArg Fin.val eq; dsimp only [t,twoSite] at e; have u := i.isLt; have v := j.isLt; dsimp only [n,twoLen] at u v; omega }
  have ranL {i : Fin m} (le : i.val<k.val) : i∈Set.range (C.place false) := ⟨⟨i.val,le⟩,Fin.ext rfl⟩
  have ranR {i : Fin m} (le : k.val < i.val) : i∈Set.range (C.place true) := ⟨⟨i.val-(k.val+1),by change i.val-(k.val+1)<m-1-k.val; omega⟩,Fin.ext (by change k.val+1+(i.val-(k.val+1))=i.val; omega)⟩
  have cover (i j : Fin m) (nz : singleWall k θ i j≠0) : ∃ b,i∈Set.range (C.place b) ∧ j∈Set.range (C.place b) := by
    rw [cut_entry] at nz; have live : ¬(i=k ∨ j=k) := by intro bl; rw [if_pos bl] at nz; exact nz rfl
    rw [if_neg live,free_entry] at nz; by_cases left : i.val<k.val ∧ j.val<k.val; · exact ⟨false,ranL left.1,ranL left.2⟩
    by_cases right : k.val < i.val ∧ k.val<j.val; · exact ⟨true,ranR right.1,ranR right.2⟩
    exfalso; apply nz; have neI : i.val≠k.val := fun e=>live (Or.inl (Fin.ext e)); have neJ : j.val≠k.val := fun e=>live (Or.inr (Fin.ext e))
    have ne : i≠j := by intro eq; subst j; omega
    rw [if_neg ne,if_neg (by omega : i.val+1≠j.val),if_neg (by omega : j.val+1≠i.val)]; simp
  have eq (b) : (singleWall k θ).submatrix (C.place b) (C.place b)=hamiltonian (n b) θ := by
    apply Matrix.ext; intro i j; rw [Matrix.submatrix_apply,cut_entry,free_entry,free_entry]; have emb := C.inj b; have equiv : C.place b i=C.place b j ↔ i=j := emb.eq_iff
    have l (i : Fin (n b)) : C.place b i≠k := by intro h; have e := congrArg Fin.val h; cases b <;> dsimp only [C,t,twoSite] at e <;> have bn := i.isLt <;> dsimp only [n,twoLen] at bn <;> omega
    have next (i j : Fin (n b)) : (C.place b i).val+1=(C.place b j).val ↔ i.val+1=j.val := by cases b <;> dsimp only [C,t,twoSite] <;> omega
    simp only [l,or_self,if_false,equiv,next]
  have res := cut_trace C reState (fun a b=>congrArg Complex.re (mul_comm a b)) (singleWall k θ) (cut_sa k θ) cover
  rw [scalar_score _ _ (cut_sa k θ)] at res; simp_rw [eq] at res; simp only [Fintype.sum_bool,scalar_score _ _ (WallRemoval.free_sa _ _),wall_trace,n,twoLen] at res
  simpa only [show m-1-k.val+1=m-k.val by omega,add_comm (wall (m-k.val) θ)] using res

end SynchronousBinary.Six.Path.Sectors
