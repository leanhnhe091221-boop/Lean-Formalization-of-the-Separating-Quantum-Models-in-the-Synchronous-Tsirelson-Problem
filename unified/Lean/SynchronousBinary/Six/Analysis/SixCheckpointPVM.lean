import SynchronousBinary.Six.Analysis.SixTransitionGraph

/-! A label PVM can be read at one identification layer. If all full scalar
walks through a checkpoint determine an observable on a later or earlier
edge, its *operator* is the same linear combination of the checkpoint
projections. No joint projection for a full walk is used. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Flow
open Finset Front ProjectionDifference
open scoped Classical ComplexOrder CStarAlgebra
variable {A I : Type*} [CStarAlgebra A]

/-- A projective measurement with the actual corner identity u. -/
structure CornerPVM (u : A) (I : Type*) [Fintype I] where
  proj : I → A
  projection : ∀ i,IsStarProjection (proj i)
  orth : ∀ {i j},i≠j → proj i*proj j=0
  total : ∑ i,proj i=u

def CornerPVM.field {u : A} [Fintype I] (P : CornerPVM u I) (f : I → ℝ) := ∑ i,f i • P.proj i

namespace Row
variable {u X : A} (p : Row u X) [Fintype I] (label : ℝ → I)
def fiber (i : I) := ∑ s∈p.sites,if label s=i then p.block s else 0
omit [Fintype I] in
lemma fiber_node (i : I) (t : ℝ) : p.fiber label i*p.block t=if label t=i then p.block t else 0 := by
  by_cases h : t∈p.sites
  · rw [fiber,sum_mul,sum_eq_single t]
    · split_ifs with v; exact (p.proj t).isIdempotentElem.eq; rw [zero_mul]
    · intro s _ ne; split_ifs; exact p.orth ne; rw [zero_mul]
    · exact fun n=>(n h).elim
  · have z : p.block t=0 := by_contra fun nz=>h ((p.occupied t).mpr nz)
    rw [z,mul_zero,ite_self]

def measurement : CornerPVM u I where
  proj := p.fiber label
  projection i := by
    have sa : IsSelfAdjoint (p.fiber label i) := isSelfAdjoint_sum _ (fun s _=>by split_ifs; exact (p.proj s).isSelfAdjoint; exact IsSelfAdjoint.zero _)
    refine ⟨?_,sa⟩; change p.fiber label i*(∑ s∈p.sites,if label s=i then p.block s else 0)=_; rw [mul_sum]; apply sum_congr rfl; intro s _
    split_ifs with eq; · rw [p.fiber_node,if_pos eq]
    · exact mul_zero _
  orth {i j} ne := by
    change p.fiber label i*(∑ s∈p.sites,if label s=j then p.block s else 0)=0; rw [mul_sum]; apply sum_eq_zero; intro s _
    split_ifs with eq; · rw [p.fiber_node,if_neg (fun e=>ne (e.symm.trans eq))]
    · exact mul_zero _
  total := by simp only [fiber]; rw [sum_comm]; simpa only [sum_ite_eq,mem_univ,if_true] using p.sum

lemma field_eq (f : I → ℝ) : (p.measurement label).field f=∑ t∈p.sites,f (label t) • p.block t := by
  change (∑ i,f i • (∑ t∈p.sites,if label t=i then p.block t else 0))=_
  simp only [smul_sum]; rw [sum_comm]; apply sum_congr rfl; intro t _; simp
end Row

namespace Chain
variable {K : ℕ} {γ r : ℝ} (C : Chain A K γ r)
private lemma joinAt {n : ℕ} (f g : ℕ → ℝ) (a : C.Walk 0 n f) (b : C.Walk (n+1) K g) (e : C.link n (f n) (g (n+1))) : C.Legal (fun k=>if k≤n then f k else g k) := by
  intro k _ hk; by_cases lt : k<n
  · simpa only [if_pos lt.le,if_pos (show k+1≤n from lt)] using a k (Nat.zero_le _) lt
  · by_cases eq : k=n
    · subst k; simpa only [if_pos le_rfl,if_neg (by omega : ¬n+1≤n)] using e
    · simpa only [if_neg (by omega : ¬k≤n),if_neg (by omega : ¬k+1≤n)] using b k (by omega) hk

lemma edge_witness {n h : ℕ} (nk : n<K) (hk : h≤K) {s t l : ℝ} (ne : C.edge n s t*C.node h l≠0) :
    ∃ f,C.Legal f ∧ f n=s ∧ f (n+1)=t ∧ f h=l := by
  have ed : C.link n s t := fun z=>ne (by rw [show C.edge n s t=0 from z,zero_mul]); let Q := C.edge n s t
  have source : Q*C.node n s=Q := by change (_*_)*_=_*_; rw [mul_assoc,←((C.transitions n nk).commute s t).eq,←mul_assoc,(C.row n|>.proj s).isIdempotentElem.eq]
  by_cases hn : h≤n
  · have test : C.node n s*C.node h l≠0 := by intro eq; apply ne; change Q*_=0; nth_rw 1 [←source]; rw [mul_assoc,eq,mul_zero]
    obtain ⟨f,hf,fs,fl⟩ := C.witness_of_overlap nk.le hk test
    have tP := C.link_target ed
    have self : C.node (n+1) t*C.node (n+1) t≠0 := ((C.row (n+1)).proj t).isIdempotentElem.eq ▸ tP
    obtain ⟨g,hg,gt,_⟩ := C.witness_of_overlap nk nk self
    refine ⟨_,C.joinAt (n := n) f g (fun i _ hi=>hf i (Nat.zero_le _) (by omega)) (fun i _ hi=>hg i (Nat.zero_le _) hi) (by rwa [fs,gt]),?_,?_,?_⟩
    · simp only [if_pos le_rfl,fs]
    · simp only [if_neg (by omega : ¬n+1≤n),gt]
    · simp only [if_pos hn,fl]
  · have test : C.node (n+1) t*C.node h l≠0 := by intro eq; exact ne (by change (_*_)*_=0; rw [mul_assoc,eq,mul_zero])
    obtain ⟨g,hg,gt,gl⟩ := C.witness_of_overlap nk hk test
    have sP := C.link_source ed; have self : C.node n s*C.node n s≠0 := ((C.row n).proj s).isIdempotentElem.eq ▸ sP
    obtain ⟨f,hf,fs,_⟩ := C.witness_of_overlap nk.le nk.le self
    refine ⟨_,C.joinAt (n := n) f g (fun i _ hi=>hf i (Nat.zero_le _) (by omega)) (fun i _ hi=>hg i (Nat.zero_le _) hi) (by rwa [fs,gt]),?_,?_,?_⟩
    · simp only [if_pos le_rfl,fs]
    · simp only [if_neg (by omega : ¬n+1≤n),gt]
    · simp only [if_neg hn,gl]

def edgeField (n : ℕ) (w : ℝ → ℝ → ℝ) := ∑ s∈(C.row n).sites,∑ t∈(C.row (n+1)).sites,w s t • C.edge n s t
lemma edge_total (n : ℕ) : ∑ s∈(C.row n).sites,∑ t∈(C.row (n+1)).sites,C.edge n s t=C.root := by
  simp only [show ∀ s, (∑ t∈(C.row (n+1)).sites,C.edge n s t)=C.node n s from Row.Transition.row_sum C.rootP.isSelfAdjoint,(C.row n).sum,node]
lemma edge_level (n : ℕ) : C.edgeField n (fun s _=>s)=C.level n := by
  simp only [edgeField,←smul_sum]; exact (sum_congr rfl (fun s _=>congrArg (s • ·) (Row.Transition.row_sum (p := C.row n) (q := C.row (n+1)) C.rootP.isSelfAdjoint s))).trans ((C.row n).expansion (C.levelU n)).symm

def readBit (γ r s t : ℝ) : ℝ := if t=γ*s-r then 1 else 0
lemma edge_bit {n : ℕ} (nk : n<K) (rn : r≠0) : C.edgeField n (readBit γ r)=C.digit n := by
  rw [(C.transitions n nk).bit_sum (C.digitU n) C.rootP.isSelfAdjoint rn]; unfold edgeField; apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _
  dsimp only [readBit]; split_ifs <;> simp [edge,Row.Transition.edge]

/-- Deterministic readout at any layer of any edge observable, simultaneously
for all the observables determined by this checkpoint. -/
theorem forced [Fintype I] {n h : ℕ} (nk : n<K) (hk : h≤K) (tag : ℝ → I) (w : ℝ → ℝ → ℝ) (a : I → ℝ)
    (condition : ∀ f,C.Legal f → w (f n) (f (n+1))=a (tag (f h))) :
    C.edgeField n w=((C.row h).measurement tag).field a := by
  have total := C.edge_total n
  have ev (l : ℝ) : C.edgeField n w*C.node h l=a (tag l) • C.node h l := by
    calc _ = ∑ s∈(C.row n).sites,∑ t∈(C.row (n+1)).sites,w s t • (C.edge n s t*C.node h l) := by simp only [edgeField,sum_mul,smul_mul_assoc]
         _ = ∑ s∈(C.row n).sites,∑ t∈(C.row (n+1)).sites,a (tag l) • (C.edge n s t*C.node h l) := by
             apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _
             by_cases z : C.edge n s t*C.node h l=0; · rw [z,smul_zero,smul_zero]
             obtain ⟨f,hf,fs,ft,fl⟩ := C.edge_witness nk hk z
             exact congrArg (· • (C.edge n s t*C.node h l)) (by simpa only [fs,ft,fl] using condition f hf)
         _ = _ := by simp only [←smul_sum,←sum_mul,total,(C.row h).left]
  have e : C.edgeField n w*C.root=C.edgeField n w := by simp only [edgeField,sum_mul,smul_mul_assoc,edge,mul_assoc,(C.row (n+1)).right C.rootP.isSelfAdjoint]
  calc _ = C.edgeField n w*(∑ s∈(C.row h).sites,(C.row h).block s) := by rw [(C.row h).sum,e]
       _ = _ := by rw [mul_sum]; rw [Row.field_eq]; exact sum_congr rfl (fun s _=>ev s)
end Chain
end SynchronousBinary.Six.Flow
