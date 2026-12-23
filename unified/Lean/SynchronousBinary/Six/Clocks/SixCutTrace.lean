import SynchronousBinary.Six.Analysis.SixDisjointIntervals

/-! A cut at a genuinely deleted site splits both incident edges, not
merely its diagonal coefficient. The score of the compressed finite path
is the sum of the interval scores, with zero mass on every omitted site. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Coefficient
open scoped Real CStarAlgebra ComplexOrder Classical

structure CutFamily (K : Type) (J : K→Type) (X : Type) where
  place : ∀ k,J k→X
  inj : ∀ k,Function.Injective (place k)
  disjoint : ∀ k l,k≠l → ∀ i j,place k i≠place l j

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] {J : K→Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)]

lemma embed_entry {T : Type} [Fintype T] [DecidableEq T] (σ : T→X) (inj : Function.Injective σ) (h : Matrix T T A) (x y : X) :
    (insertion (A:=A) σ*h*(insertion (A:=A) σ)ᴴ) x y=∑ a,∑ b,if σ a=x ∧ σ b=y then h a b else 0 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,insertion,Finset.sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split_ifs <;> simp_all

lemma embed_at {T : Type} [Fintype T] [DecidableEq T] (σ : T→X) (inj : Function.Injective σ) (h : Matrix X X A) (x y : X) :
    (insertion (A:=A) σ*(h.submatrix σ σ)*(insertion (A:=A) σ)ᴴ) x y=if x∈Set.range σ ∧ y∈Set.range σ then h x y else 0 := by
  rw [embed_entry σ inj]; by_cases hit : x∈Set.range σ ∧ y∈Set.range σ
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hit
    simp [inj.eq_iff,Matrix.submatrix_apply,ite_and]
  · rw [if_neg hit]; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; rw [if_neg (fun eq=>hit ⟨⟨a,eq.1⟩,⟨b,eq.2⟩⟩)]

lemma cut_trace (C : CutFamily K J X) (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (h : Matrix X X A) (sa : IsSelfAdjoint h)
    (covered : ∀ i j,h i j≠0 → ∃ k,i∈Set.range (C.place k) ∧ j∈Set.range (C.place k)) :
    arrayScore τ.toLinearMap h=∑ k,arrayScore τ.toLinearMap (h.submatrix (C.place k) (C.place k)) := by
  let V := fun k=>insertion (A:=A) (C.place k); let iso (k) := insertion_iso (A:=A) _ (C.inj k)
  let H := fun k=>block (h.submatrix (C.place k) (C.place k))
  have dim : (∑ k,(rectFold (V k) (iso k)).embed (H k))=block h := by
    apply CStarMatrix.ext; intro i j; change (∑ k,V k*h.submatrix (C.place k) (C.place k)*(V k)ᴴ) i j=h i j
    simp only [Matrix.sum_apply,V,embed_at _ (C.inj _)]; by_cases z : h i j=0
    · simp [z]
    · obtain ⟨k,L,R⟩ := covered i j z; rw [sum_eq_single k,if_pos ⟨L,R⟩]
      · intro l _ ne; rw [if_neg (fun pair=>by obtain ⟨a,ha⟩ := pair.1; obtain ⟨b,hb⟩ := L; exact C.disjoint l k ne a b (ha.trans hb.symm))]
      · simp
  have t := chart_sum_trace τ cyc V iso (fun k l ne=>insertion_disjoint _ _ (C.disjoint k l ne)) H (fun k=>by change block ((h.submatrix (C.place k) (C.place k))ᴴ)=_; rw [Matrix.conjTranspose_submatrix,show hᴴ=h from sa.star_eq])
  rw [dim] at t; exact t

variable {n : ℕ}
lemma weighted_read (s : Fin n→SiteData (1:A)) (d θ : ℝ) (i j : Fin n) :
    weighted s d θ i j=(s i).keep* ((if i=j then (-2*cos θ) • (s i).pvm.field (fun t=>mass ((s i).x t)) else 0)+((if i.val+1=j.val then (s j).weight d else 0)+(if j.val+1=i.val then star ((s i).weight d) else 0)))*(s j).keep := by
  rw [weighted_formula,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]; dsimp only [upper]; split_ifs <;> simp

/-- Any increasing contiguous window reads exactly the same path formula;
there is no new return edge after reindexing the interval. -/
lemma weighted_restrict (s : Fin n→SiteData (1:A)) (d θ : ℝ) {l : ℕ} (offset : ℕ) (fit : offset+l≤n) :
    let t := fun i : Fin l=>(⟨offset+i.val,by omega⟩ : Fin n)
    (weighted s d θ).submatrix t t=weighted (fun i=>s (t i)) d θ := by
  dsimp only; apply Matrix.ext; intro i j; simp only [Matrix.submatrix_apply,weighted_read]
  let t := fun i : Fin l=>(⟨offset+i.val,by omega⟩ : Fin n)
  have eq : t i=t j ↔ i=j := by
    constructor
    · intro h; apply Fin.ext; have e := congrArg Fin.val h; change offset+i.val=offset+j.val at e; omega
    · exact congrArg t
  change (s (t i)).keep*((if t i=t j then _ else _)+((if offset+i.val+1=offset+j.val then _ else _)+(if offset+j.val+1=offset+i.val then _ else _)))*(s (t j)).keep=_
  simp only [eq,show offset+i.val+1=offset+j.val ↔ i.val+1=j.val by omega,show offset+j.val+1=offset+i.val ↔ j.val+1=i.val by omega]; rfl

end SynchronousBinary.Six.Path.BlockTrace
