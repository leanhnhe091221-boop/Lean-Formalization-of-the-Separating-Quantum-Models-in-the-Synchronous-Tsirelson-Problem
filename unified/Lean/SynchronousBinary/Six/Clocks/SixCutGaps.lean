import SynchronousBinary.Six.Clocks.SixCutTrace

/-! Successive deleted sites delimit open intervals. Two virtual boundary
sites `-1` and `n` are included automatically, so there is neither a fictitious
periodic edge nor an uncontrolled endpoint piece. -/
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Path.Cuts
open Finset Real BlockTrace
open scoped Classical CStarAlgebra ComplexOrder

structure Gap (walls : Finset ℤ) where
  left : walls
  right : walls
  lt : left.val<right.val
  empty : ∀ t∈walls,¬(left.val<t ∧ t<right.val)
instance (walls : Finset ℤ) : Fintype (Gap walls) := Fintype.ofInjective (fun g : Gap walls=>(g.left,g.right)) (by intro a b e; cases a; cases b; simp_all only [Prod.mk.injEq])
instance (walls : Finset ℤ) : DecidableEq (Gap walls) := Classical.decEq _
namespace Gap
variable {walls : Finset ℤ}
def len (g : Gap walls) := (g.right.val-g.left.val-1).toNat
def offset (g : Gap walls) := (g.left.val+1).toNat
lemma enter (g : Gap walls) {n : ℕ} (boxed : ∀ z∈walls,(-1:ℤ)≤z ∧ z≤n) : g.offset+g.len≤n := by
  have h := (boxed _ g.left.property).1; have b := (boxed _ g.right.property).2; have l := g.lt; dsimp [offset,len]; omega

def site (g : Gap walls) {n : ℕ} (boxed : ∀ z∈walls,(-1:ℤ)≤z ∧ z≤n) (i : Fin g.len) : Fin n := ⟨g.offset+i.val,by have := g.enter boxed; omega⟩
lemma range_iff (g : Gap walls) {n : ℕ} (boxed : ∀ z∈walls,(-1:ℤ)≤z ∧ z≤n) (i : Fin n) : i∈Set.range (g.site boxed) ↔ g.left.val<(i.val:ℤ) ∧ (i.val:ℤ)<g.right.val := by
  have low := (boxed _ g.left.property).1; have cap := g.lt
  constructor
  · rintro ⟨j,rfl⟩; have lim := j.isLt; dsimp only [site,offset,len] at *; omega
  · rintro ⟨l,r⟩; let j : Fin g.len := ⟨i.val-g.offset,by dsimp [len,offset]; omega⟩; exact ⟨j,Fin.ext (by dsimp [site,j,offset]; omega)⟩
lemma unique_at {a b : Gap walls} {x : ℤ} (l : a.left.val<x ∧ x<a.right.val) (r : b.left.val<x ∧ x<b.right.val) : a=b := by
  have left : a.left=b.left := by
    apply Subtype.ext; by_contra! ne; rcases lt_or_gt_of_ne ne with h|h
    · exact a.empty _ b.left.property ⟨h,lt_trans r.1 l.2⟩
    · exact b.empty _ a.left.property ⟨h,lt_trans l.1 r.2⟩
  have right : a.right=b.right := by
    apply Subtype.ext; by_contra! ne; rcases lt_or_gt_of_ne ne with h|h
    · exact b.empty _ a.right.property ⟨lt_trans r.1 l.2,h⟩
    · exact a.empty _ b.right.property ⟨lt_trans l.1 r.2,h⟩
  cases a; cases b; simp_all
end Gap

def closedWalls {n : ℕ} (dead : Finset (Fin n)) : Finset ℤ := {-1,(n:ℤ)}∪dead.image (fun i=>(i.val:ℤ))
lemma endpoints {n : ℕ} (dead : Finset (Fin n)) : ∀ z∈closedWalls dead,(-1:ℤ)≤z ∧ z≤n := by
  intro z hz; rcases mem_union.mp hz with e|e
  · simp only [mem_insert,mem_singleton] at e; rcases e with rfl|rfl <;> omega
  · obtain ⟨i,_,rfl⟩ := mem_image.mp e; have := i.isLt; omega
lemma internal {n : ℕ} (dead : Finset (Fin n)) (i : Fin n) : (i.val:ℤ)∈closedWalls dead ↔ i∈dead := by
  simp only [closedWalls,mem_union,mem_insert,mem_singleton,mem_image]; constructor
  · rintro (e|⟨j,hj,eq⟩)
    · omega
    · exact Fin.ext (by omega : j.val=i.val) ▸ hj
  · intro h; exact Or.inr ⟨i,h,rfl⟩

lemma enclosing {n : ℕ} (dead : Finset (Fin n)) (i : Fin n) (live : i∉dead) : ∃ g : Gap (closedWalls dead),g.left.val<(i.val:ℤ) ∧ (i.val:ℤ)<g.right.val := by
  let w := closedWalls dead; let u := (i.val:ℤ); let a := w.filter (·<u); let b := w.filter (u<·)
  have lo : -1∈w := by simp [w,closedWalls]
  have hi : (n:ℤ)∈w := by simp [w,closedWalls]
  have an : a.Nonempty := ⟨-1,mem_filter.mpr ⟨lo,by dsimp [u]; omega⟩⟩; have bn : b.Nonempty := ⟨_,mem_filter.mpr ⟨hi,by dsimp [u]; omega⟩⟩
  let x := a.max' an; let y := b.min' bn; obtain ⟨xm,xl⟩ := mem_filter.mp (a.max'_mem an); obtain ⟨ym,yl⟩ := mem_filter.mp (b.min'_mem bn)
  have left : x<u := xl; have right : u<y := yl
  refine ⟨⟨⟨x,xm⟩,⟨y,ym⟩,lt_trans left right,?_⟩,left,right⟩; intro t ht pair
  rcases lt_trichotomy t u with e|eq|e
  · exact (not_lt_of_ge (a.le_max' _ (mem_filter.mpr ⟨ht,e⟩))) pair.1
  · apply live; apply (internal dead i).mp; change u∈w; rwa [←eq]
  · exact (not_lt_of_ge (b.min'_le _ (mem_filter.mpr ⟨ht,e⟩))) pair.2

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}
/-- Decompose the exact weighted path at any collection of zero keep
projections. All omitted endpoint and interior entries are justified. -/
theorem at_walls (s : Fin n→SiteData (1:A)) (dead : Finset (Fin n)) (zero : ∀ i∈dead,(s i).keep=0) (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (d θ : ℝ) :
    arrayScore τ.toLinearMap (weighted s d θ)=∑ g : Gap (closedWalls dead),arrayScore τ.toLinearMap (weighted (fun i=>s (g.site (endpoints dead) i)) d θ) := by
  let site := fun g : Gap (closedWalls dead)=>g.site (endpoints dead)
  let C : CutFamily (Gap (closedWalls dead)) (fun g=>Fin g.len) (Fin n) := {
    place:=site
    inj:=fun g i j e=>Fin.ext (by have eq := congrArg Fin.val e; change g.offset+i.val=g.offset+j.val at eq; omega)
    disjoint:=fun g f ne i j e=>ne (Gap.unique_at ((g.range_iff (endpoints dead) _).mp ⟨i,rfl⟩) ((f.range_iff (endpoints dead) _).mp ⟨j,e.symm⟩)) }
  have covered (i j : Fin n) (nz : (weighted s d θ) i j≠0) : ∃ k,i∈Set.range (C.place k) ∧ j∈Set.range (C.place k) := by
    have hi : i∉dead := fun z=>nz (by rw [weighted_read,zero _ z,zero_mul,zero_mul])
    have hj : j∉dead := fun z=>nz (by rw [weighted_read,zero _ z,mul_zero])
    have dist : i.val≤j.val+1 ∧ j.val ≤ i.val+1 := by
      by_contra! bad; have ne : i≠j := by intro e; subst j; omega
      apply nz; rw [weighted_read,if_neg ne,if_neg (by omega : i.val+1≠j.val),if_neg (by omega : j.val+1≠i.val)]; simp
    obtain ⟨g,l,r⟩ := enclosing dead i hi
    have jL : g.left.val≠(j.val:ℤ) := fun e=>hj ((internal dead j).mp (e ▸ g.left.property))
    have jR : g.right.val≠(j.val:ℤ) := fun e=>hj ((internal dead j).mp (e ▸ g.right.property))
    exact ⟨g,(g.range_iff (endpoints dead) i).mpr ⟨l,r⟩,(g.range_iff (endpoints dead) j).mpr (by constructor <;> omega)⟩
  have sa : IsSelfAdjoint (weighted s d θ) := path_selfAdjoint (e:=(1:A)) (show IsSelfAdjoint (1:A) from star_one _) s d (-1) 0 (2*cos θ) (-(2*cos θ))
  rw [cut_trace C τ cyc (weighted s d θ) sa covered]; apply sum_congr rfl; intro g _; rw [show (weighted s d θ).submatrix (C.place g) (C.place g)=_ from weighted_restrict s d θ g.offset (g.enter (endpoints dead))]; rfl

end SynchronousBinary.Six.Path.Cuts
