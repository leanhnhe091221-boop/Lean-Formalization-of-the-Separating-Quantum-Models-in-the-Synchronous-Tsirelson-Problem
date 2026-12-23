import SynchronousBinary.Six.Geometry.SixRootColumns
import SynchronousBinary.Six.Pencils.SixSpectralTransitions

/-! Extraction from the *same* recovered geometry: a closed finite-level graph
in the unpaired root corner. Edges carry projections and are labelled by the
actual digit. No conjugacy of the return map with the identity is required. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Flow
open Finset Front VonNeumannOrder ProjectionDifference
open scoped CStarAlgebra ComplexOrder Classical
variable {A : Type*} [CStarAlgebra A]

structure Chain (A : Type*) [CStarAlgebra A] (K : ℕ) (γ r : ℝ) where
  root : A
  rootP : IsStarProjection root
  level : ℕ → A
  digit : ℕ → A
  row : ∀ n,Row root (level n)
  transitions : ∀ n,n<K → Row.Transition (row n) (row (n+1)) (digit n) γ r
  start : level 0=root
  finish : level K=root
  levelU : ∀ n,level n*root=level n
  digitU : ∀ n,digit n*root=digit n

end SynchronousBinary.Six.Flow
namespace SynchronousBinary.Six.Front.Geometry
open Flow Finset VonNeumannOrder OperatorSupport ProjectionDifference
open scoped CStarAlgebra ComplexOrder Classical
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
variable (G : Geometry M σ γ r d α)

lemma atRoot_sa (n : ℕ) (z : M.toStarSubalgebra) (sa : IsSelfAdjoint z) : IsSelfAdjoint (G.atRoot n z) := by
  change star (star (G.column n)*z*G.column n)=_; simp only [star_mul,sa.star_eq,star_star,mul_assoc,atRoot,entry]
lemma atRoot_proj (n : ℕ) (p : M.toStarSubalgebra) (hp : IsStarProjection p) (comm : Commute (G.orbit n) p) : IsStarProjection (G.atRoot n p) :=
  ⟨by change G.atRoot n p*G.atRoot n p=G.atRoot n p; rw [←G.atRoot_mul n p p comm,hp.isIdempotentElem.eq],G.atRoot_sa n p hp.isSelfAdjoint⟩
private lemma atom_comm {a : M.toStarSubalgebra} (sa : IsSelfAdjoint a) (e : Commute a G.S.E) (x : Commute a G.D) (t : ℝ) : Commute a (G.atom t) := e.mul_right ((Commute.one_right _).sub_right (support_commute M _ _ sa (x.sub_right (e.smul_right t))))

lemma atRoot_one (n : ℕ) (h : G.orbit n=G.m₀.root) : G.atRoot n G.D=G.m₀.root := by
  have fix := G.column_fixed n; rw [h] at fix
  have rd : G.D*G.column n=G.column n := by nth_rw 1 [←fix]; rw [←mul_assoc,G.m₀.at_one,fix]
  change star (G.column n)*G.D*G.column n=_; rw [mul_assoc,rd]; exact (G.column_spec n).2.2.1

/-- The finite support is proved from the forward reachable band, not
postulated as a hypothesis about the competitor's spectrum. -/
def rootRow (tr : ∀ x y,σ (x*y)=σ (y*x)) (com : Commute G.D G.S.B) (n : ℕ) (od : Commute (G.orbit n) G.D) : Row G.m₀.root (G.atRoot n G.D) := by
  let e := G.m₀.root; let w := G.column n; let q := G.orbit n; let I := reachable γ r n
  let p (t : ℝ) := G.atRoot n (G.atom t)
  obtain ⟨hq,le,_⟩ := G.orbit_spec tr n
  have qe : Commute q G.S.E := ((hq.le_iff_mul_eq_left G.S.eP).mp le).trans ((hq.le_iff_mul_eq_right G.S.eP).mp le).symm
  have commute (t) := G.atom_comm hq.isSelfAdjoint qe od t
  have ortho {s t : ℝ} (ne : s≠t) : p s*p t=0 := by
    change G.atRoot n _*G.atRoot n _=_; rw [←G.atRoot_mul n _ _ (commute t),G.atom_orth ne]; simp [atRoot,entry]
  have all : ∑ s∈I,p s=e := by
    have fix : G.band I*w=w := calc G.band I*w=G.band I*(q*w) := by rw [show q*w=w from G.column_fixed n]
                                    _ = w := by rw [←mul_assoc,show G.band I*q=q from G.orbit_in_band com n]; exact G.column_fixed n
    calc _ = star w*(G.band I)*w := by simp only [band,mul_sum,sum_mul,p,atRoot,entry,w]
         _ = e := by rw [mul_assoc,fix]; exact (G.column_spec n).2.2.1
  have inI (s : ℝ) (ne : p s≠0) : s∈I := by
    by_contra out; have hs : p s*e=p s := (G.atRoot_support n _).right
    rw [←all,mul_sum,sum_eq_zero (fun t mem=>ortho (s := s) (t := t) (fun v=>out (v.symm ▸ mem)))] at hs; exact ne hs.symm
  refine ⟨I.filter (fun s=>p s≠0),p,fun s=>(mem_filter).trans ⟨And.right,fun h=>⟨inI s h,h⟩⟩,fun s=>G.atRoot_proj n _ (G.atom_proj s) (commute s),fun h=>ortho h,?_,?_⟩
  · exact (sum_subset (filter_subset ..) (fun s mem h=>by by_contra nz; exact h (mem_filter.mpr ⟨mem,nz⟩))).trans all
  · intro s; change G.atRoot n _*G.atRoot n _=_; rw [←G.atRoot_mul _ _ _ (commute s),(G.atom_eigen s).2]; simp only [atRoot,entry,p,mul_smul_comm,smul_mul_assoc]

/-- Concrete transition chain obtained from the post-limit readout. All
operators are inside the ambient matrix algebra, supported on the same root. -/
theorem root_chain {K : ℕ} (tr : ∀ x y,σ (x*y)=σ (y*x)) (com : Commute G.D G.S.B) (ph : G.Phases (Fin K)) (orbit : ∀ i,ph.q i=G.orbit i.val) (rn : r≠0) :
    ∃ C : Chain M.toStarSubalgebra K γ r,C.root=G.m₀.root ∧ (∀ n≤K,C.level n=G.atRoot n G.D) ∧ ∀ n<K,C.digit n=G.atRoot n G.S.B := by
  let e := G.m₀.root
  have ret : G.orbit K=e := G.orbit_return (by simpa only [orbit] using ph.sum)
  have sd : Commute e G.D := by
    change G.m₀.root*G.D=G.D*G.m₀.root; rw [G.m₀.at_one]; simpa only [star_mul,G.m₀.hp.isSelfAdjoint.star_eq,G.dp.isSelfAdjoint.star_eq] using congrArg star G.m₀.at_one
  have od (n) (h : n≤K) : Commute (G.orbit n) G.D := by
    rcases h.eq_or_lt with rfl|v
    · rw [ret]; exact sd
    · simpa only [orbit] using ph.base ⟨n,v⟩
  have ob (n) (h : n<K) : Commute (G.orbit n) G.S.B := by simpa only [orbit] using ph.bit ⟨n,h⟩
  let X n := G.atRoot (min n K) G.D; let B n := G.atRoot n G.S.B
  let row (n : ℕ) : Row e (X n) := G.rootRow tr com _ (od _ (min_le_right n K))
  have move (n : ℕ) (h : n<K) : Row.Transition (row n) (row (n+1)) (B n) γ r := by
    have comm : Commute (X n) (B n) := by
      change Commute (G.atRoot (min n K) G.D) (G.atRoot n G.S.B); rw [min_eq_left h.le]; change _*_=_*_
      rw [←G.atRoot_mul n _ _ (ob n h),←G.atRoot_mul n _ _ (od n h.le),com.eq]
    exact Row.transition (row n) (row (n+1)) G.m₀.hp.isSelfAdjoint (G.atRoot_sa _ _ G.dp.isSelfAdjoint) (G.atRoot_sa _ _ G.dp.isSelfAdjoint) (G.atRoot_proj _ _ G.S.bP (ob n h)) (G.atRoot_support _ _).right comm rn
      (by change X (n+1)=γ • X n-r • B n; simp only [X,B,min_eq_left h.le,min_eq_left (show n+1≤K from h)]; exact G.coordinate_recurrence n)
  let C : Chain M.toStarSubalgebra K γ r := ⟨e,G.m₀.hp,X,B,row,move,by change G.atRoot (min 0 K) G.D=e; rw [Nat.zero_min]; exact G.atRoot_one 0 rfl,
    by change G.atRoot (min K K) G.D=e; rw [min_self]; exact G.atRoot_one _ ret,
    fun n=>(G.atRoot_support _ _).right,fun n=>(G.atRoot_support _ _).right⟩
  exact ⟨C,rfl,fun n h=>by change G.atRoot (min n K) G.D=_; rw [min_eq_left h],fun _ _=>rfl⟩
end SynchronousBinary.Six.Front.Geometry
