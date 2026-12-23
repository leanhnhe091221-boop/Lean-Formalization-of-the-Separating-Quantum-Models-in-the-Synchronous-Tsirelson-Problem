import SynchronousBinary.Six.Geometry.SixRootChain

/-! A nonzero projection product at two times implies the existence of a
path through the two prescribed vertices. This is one-way: we never infer
a joint measurement or a nonzero long product merely from a graph path. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Flow.Chain
open Finset Front
open scoped Classical
variable {A : Type*} [CStarAlgebra A] {K : ℕ} {γ r : ℝ} (C : Chain A K γ r)
abbrev node (n : ℕ) (s : ℝ) := (C.row n).block s
abbrev edge (n : ℕ) (s t : ℝ) := C.node n s*C.node (n+1) t
def link (n : ℕ) (s t : ℝ) : Prop := C.edge n s t≠0

def Walk (a b : ℕ) (f : ℕ → ℝ) := ∀ n,a≤n → n<b → C.link n (f n) (f (n+1))
def Legal (f : ℕ → ℝ) := C.Walk 0 K f
lemma link_source {n : ℕ} {s t : ℝ} (h : C.link n s t) : C.node n s≠0 := fun z=>h (by rw [edge,z,zero_mul])
lemma link_target {n : ℕ} {s t : ℝ} (h : C.link n s t) : C.node (n+1) t≠0 := fun z=>h (by rw [edge,z,mul_zero])

private lemma outgoing {n : ℕ} {s : ℝ} (h : C.node n s≠0) : ∃ t,C.link n s t := by
  by_contra! no
  have z := Row.Transition.row_sum (p := C.row n) (q := C.row (n+1)) C.rootP.isSelfAdjoint s
  apply h; exact z.symm.trans (sum_eq_zero (fun t _=>not_ne_iff.mp (no t)))
private lemma incoming {n : ℕ} {t : ℝ} (h : C.node (n+1) t≠0) : ∃ s,C.link n s t := by
  by_contra! no
  have z := Row.Transition.col_sum (p := C.row n) (q := C.row (n+1)) t
  apply h; exact z.symm.trans (sum_eq_zero (fun s _=>not_ne_iff.mp (no s)))

private lemma prefix_path (n : ℕ) (s : ℝ) (nz : C.node n s≠0) : ∃ f : ℕ → ℝ, C.Walk 0 n f ∧ f n=s := by
  induction n generalizing s with
  | zero => exact ⟨fun _=>s,fun _ _ lt=>(Nat.not_lt_zero _ lt).elim,rfl⟩
  | succ n ih => obtain ⟨t,link⟩ := C.incoming nz; obtain ⟨f,path,last⟩ := ih t (C.link_source link)
                 let g (k : ℕ) := if k=n+1 then s else f k
                 refine ⟨g,?_,if_pos rfl⟩; intro k _ hk; by_cases e : k=n
                 · subst k; simpa only [g,if_neg (by omega : n≠n+1),if_pos rfl,last] using link
                 · simpa only [g,if_neg (by omega : k≠n+1),if_neg (by omega : k+1≠n+1)] using path k (Nat.zero_le _) (by omega)
private lemma suffix_path (a l : ℕ) (s : ℝ) (nz : C.node a s≠0) : ∃ f : ℕ → ℝ,C.Walk a (a+l) f ∧ f a=s := by
  induction l generalizing a s with
  | zero => exact ⟨fun _=>s,fun k lo hi=>by omega,rfl⟩
  | succ l ih =>
    obtain ⟨t,link⟩ := C.outgoing nz; obtain ⟨f,path,head⟩ := ih (a+1) t (C.link_target link)
    let g (k : ℕ) := if k=a then s else f k
    refine ⟨g,?_,if_pos rfl⟩; intro k lo hi; by_cases e : k=a
    · subst k; simpa only [g,if_pos rfl,if_neg (by omega : a+1≠a),head] using link
    · simpa only [g,if_neg e,if_neg (by omega : k+1≠a)] using path k (by omega) (by omega)

/-- A nonzero product of *endpoint* projections necessitates a graph walk.
Inserting an intermediate resolution suffices for this implication. -/
lemma bridge (a l : ℕ) (s t : ℝ) (nz : C.node a s*C.node (a+l) t≠0) : ∃ f : ℕ → ℝ,C.Walk a (a+l) f ∧ f a=s ∧ f (a+l)=t := by
  induction l generalizing a s with
  | zero => have e : s=t := by by_contra h; exact nz ((C.row a).orth h)
            exact ⟨fun _=>t,fun k lo hi=>by omega,e.symm,rfl⟩
  | succ l ih =>
    let b := a+(l+1); let u := C.node a s; let v := C.node b t
    have eq : ∑ z∈(C.row (a+1)).sites,u*C.node (a+1) z*v=u*v := by rw [←sum_mul,←mul_sum,(C.row (a+1)).sum,show u*C.root=u from (C.row a).right C.rootP.isSelfAdjoint s]
    have existsZ : ∃ z∈(C.row (a+1)).sites,u*C.node (a+1) z*v≠0 := by by_contra! h; exact nz (eq.symm.trans (sum_eq_zero h))
    obtain ⟨z,_,non⟩ := existsZ
    have link : C.link a s z := fun h=>non (by change u*C.node (a+1) z=0 at h; rw [h,zero_mul])
    have nn : C.node (a+1) z*C.node (a+1+l) t≠0 := by
      have e : a+1+l=b := by dsimp [b]; omega
      rw [e]; intro h; apply non; rw [mul_assoc,show C.node (a+1) z*v=0 from h,mul_zero]
    obtain ⟨f,path,head,last⟩ := ih (a+1) z nn
    let g (k : ℕ) := if k=a then s else f k
    refine ⟨g,?_,if_pos rfl,by dsimp [g]; rw [if_neg (by omega : a+(l+1)≠a),←show a+1+l=a+(l+1) by omega,last]⟩
    intro k lo hi; by_cases e : k=a
    · subst k; simpa only [g,if_pos rfl,if_neg (by omega : a+1≠a),head] using link
    · simpa only [g,if_neg e,if_neg (by omega : k+1≠a)] using path k (by omega) (by omega)

/-- Extend a finite walk in both directions, without assuming a joint product
for the walk. Only existence of a nonzero vertex at each end is used. -/
lemma extend {a b : ℕ} (ab : a≤b) (bk : b≤K) (f : ℕ → ℝ) (walk : C.Walk a b f) (na : C.node a (f a)≠0) (nb : C.node b (f b)≠0) :
    ∃ g : ℕ → ℝ,C.Legal g ∧ ∀ n,a≤n → n≤b → g n=f n := by
  obtain ⟨p,pre,ep⟩ := C.prefix_path a (f a) na; obtain ⟨q,post,eq⟩ := C.suffix_path b (K-b) (f b) nb
  let g n := if n<a then p n else if n≤b then f n else q n
  refine ⟨g,?_,fun n lo hi=>by simp only [g,if_neg (not_lt.mpr lo),if_pos hi]⟩
  intro n _ hn; by_cases l : n<a
  · have h := pre n (by omega) l; by_cases near : n+1=a
    · simpa only [g,if_pos l,near,lt_irrefl,if_false,if_pos ab,ep] using h
    · simpa only [g,if_pos l,if_pos (by omega : n+1<a)] using h
  · by_cases u : n<b
    · simpa only [g,if_neg l,if_neg (by omega : ¬n+1<a),if_pos u.le,if_pos (show n+1≤b from u)] using walk n (by omega) u
    · have h := post n (by omega) (by omega); by_cases e : n=b
      · subst n; simpa only [g,if_neg l,if_pos le_rfl,if_neg (by omega : ¬b+1<a),if_neg (by omega : ¬b+1≤b),eq] using h
      · simpa only [g,if_neg l,if_neg (by omega : ¬n≤b),if_neg (by omega : ¬n+1<a),if_neg (by omega : ¬n+1≤b)] using h

lemma witness_of_overlap {a b : ℕ} (aK : a≤K) (bK : b≤K) {s t : ℝ} (nz : C.node a s*C.node b t≠0) : ∃ f,C.Legal f ∧ f a=s ∧ f b=t := by
  have dir {a b : ℕ} {s t : ℝ} (ab : a≤b) (bK : b≤K) (h : C.node a s*C.node b t≠0) : ∃ f,C.Legal f ∧ f a=s ∧ f b=t := by
    obtain ⟨f,path,head,last⟩ := C.bridge a (b-a) s t (by rwa [Nat.add_sub_of_le ab])
    rw [Nat.add_sub_of_le ab] at path last
    have na : C.node a (f a)≠0 := head ▸ (fun e=>h (by rw [e,zero_mul]))
    have nb : C.node b (f b)≠0 := last ▸ (fun e=>h (by rw [e,mul_zero]))
    obtain ⟨g,hg,agree⟩ := C.extend ab bK f path na nb
    exact ⟨g,hg,(agree a le_rfl ab).trans head,(agree b ab le_rfl).trans last⟩
  rcases le_total a b with ab|ba; · exact dir ab bK nz
  have h : C.node b t*C.node a s≠0 := by intro eq; apply nz; simpa only [star_mul,(C.row a|>.proj s).isSelfAdjoint.star_eq,(C.row b|>.proj t).isSelfAdjoint.star_eq,star_zero] using congrArg star eq
  obtain ⟨f,hf,eq,eq'⟩ := dir ba aK h; exact ⟨f,hf,eq',eq⟩

end SynchronousBinary.Six.Flow.Chain
