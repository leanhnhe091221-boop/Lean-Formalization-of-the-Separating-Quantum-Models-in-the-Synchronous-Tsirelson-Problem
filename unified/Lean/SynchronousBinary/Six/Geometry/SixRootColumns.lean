import SynchronousBinary.Six.Analysis.SixRecoveredTest

/-! Coordinate columns at the unpaired root. These are rectangular operators;
no assumption of a trivial holonomy on returning to the root is needed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front.Geometry
open VonNeumannOrder
open scoped CStarAlgebra ComplexOrder
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
variable (G : Geometry M σ γ r d α)

def column : ℕ → M.toStarSubalgebra
  | 0 => G.m₀.root
  | n+1 => G.T.val*column n

lemma column_spec (n : ℕ) : let w := G.column n; let e := G.m₀.root
    G.S.E*w=w ∧ w*e=w ∧ star w*w=e ∧ w*star w=G.orbit n := by
  induction n with
  | zero => have se := G.m₀.hp.isSelfAdjoint.star_eq; have pe := G.m₀.hp.isIdempotentElem.eq
            simpa only [column,orbit,se,pe,and_true] using (G.m₀.hp.le_iff_mul_eq_right G.S.eP).mp G.m₀.le
  | succ n ih =>
    obtain ⟨ef,fe,ini,fin⟩ := ih
    have ti : star G.T.val*G.T.val=G.S.E := G.ti; have et : G.S.E*G.T.val=G.T.val := G.tf ▸ G.T.final_mul
    change G.S.E*(G.T.val*G.column n)=_ ∧ _ ∧ _ ∧ _
    simp only [column,orbit,star_mul,mul_assoc] at ef fe ini fin ⊢
    exact ⟨by rw [←mul_assoc,et],by rw [fe],by rw [←mul_assoc (star G.T.val),ti,ef,ini],by rw [←mul_assoc (G.column n),fin]⟩

lemma column_fixed (n : ℕ) : G.orbit n*G.column n=G.column n := by
  obtain ⟨_,e,i,f⟩ := G.column_spec n; rw [←f,mul_assoc,i,e]

lemma column_orth {i j : ℕ} (h : G.orbit i*G.orbit j=0) : star (G.column i)*G.column j=0 := by
  have vi : star (G.column i)*G.orbit i=star (G.column i) := by
    obtain ⟨_,e,ini,fin⟩ := G.column_spec i
    have p : IsSelfAdjoint (G.orbit i) := fin ▸ IsSelfAdjoint.mul_star_self _
    simpa only [star_mul,p.star_eq] using congrArg star (G.column_fixed i)
  calc star (G.column i)*G.column j = (star (G.column i)*G.orbit i)*(G.orbit j*G.column j) := by rw [vi,G.column_fixed]
       _ = _ := by rw [mul_assoc,←mul_assoc (G.orbit i),h,zero_mul,mul_zero]

def entry (i j : ℕ) (z : M.toStarSubalgebra) := star (G.column i)*z*G.column j
def atRoot (i : ℕ) (z : M.toStarSubalgebra) := G.entry i i z

lemma atRoot_support (i : ℕ) (z : M.toStarSubalgebra) : Rect G.m₀.root G.m₀.root (G.atRoot i z) := by
  have vr := (G.column_spec i).2.1
  have lv : G.m₀.root*star (G.column i)=star (G.column i) := by simpa only [star_mul,G.m₀.hp.isSelfAdjoint.star_eq] using congrArg star vr
  exact ⟨by change _*(star (G.column i)*z*G.column i)=_; rw [←mul_assoc,←mul_assoc,lv]; rfl,by change (star (G.column i)*z*G.column i)*_= _; rw [mul_assoc,vr]; rfl⟩

lemma atRoot_mul (i : ℕ) (a b : M.toStarSubalgebra) (hb : Commute (G.orbit i) b) : G.atRoot i (a*b)=G.atRoot i a*G.atRoot i b := by
  let w := G.column i; let q := G.orbit i
  have fq : q*w=w := G.column_fixed i; have fin : w*star w=q := (G.column_spec i).2.2.2
  change star w*(a*b)*w=(star w*a*w)*(star w*b*w)
  calc _ = star w*a*(b*(q*w)) := by rw [fq]; simp only [mul_assoc]
       _ = star w*a*((q*b)*w) := by rw [show q*b=b*q from hb.eq,mul_assoc b]
       _ = _ := by rw [←fin]; simp only [mul_assoc]

lemma coordinate_recurrence (i : ℕ) : G.atRoot (i+1) G.D=γ • G.atRoot i G.D-r • G.atRoot i G.S.B := by
  change star (G.T.val*G.column i)*G.D*(G.T.val*G.column i)=_
  calc _ = star (G.column i)*(star G.T.val*G.D*G.T.val)*G.column i := by simp only [star_mul,mul_assoc]
       _ = _ := by rw [G.shift,G.recursion]; simp only [atRoot,entry,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]

lemma atRoot_trace {k : ℕ} (sum : ∑ i : Fin k,G.orbit i.val=G.S.E) (tr : ∀ a b,σ (a*b)=σ (b*a)) (z : M.toStarSubalgebra) (fix : z*G.S.E=z) :
    G.trace z=∑ i : Fin k,G.trace (G.atRoot i.val z) := by
  let τ := G.trace; have cyc (a b) : τ (a*b)=τ (b*a) := congrArg Complex.re (tr a b)
  calc τ z = τ (z*(∑ i : Fin k,G.orbit i.val)) := by rw [sum,fix]
       _ = _ := by rw [Finset.mul_sum,map_sum]; apply Finset.sum_congr rfl; intro i _; rw [←(G.column_spec i.val).2.2.2,←mul_assoc,cyc _ (star (G.column i.val)),←mul_assoc]; rfl

/-- The ideal square-root weight rotates with the level through the horizontal
shift. This identity uses a corner unitary, not a full-space unitary. -/
lemma rotate_weight : G.w*star G.T.val=star G.T.val*CFC.sqrt (G.S.E-G.D^2) := by
  let E := G.S.E; let t := G.T.val; let z := CFC.sqrt (E-G.D^2)
  have ti : star t*t=E := G.ti; have tf : t*star t=E := G.tf
  have et : E*t=t := by change G.S.E*G.T.val=G.T.val; rw [←G.tf,G.T.final_mul]
  have es : star t*E=star t := by simpa only [star_mul,show star E=E from G.S.eP.isSelfAdjoint.star_eq] using congrArg star et
  have ht : star t*E*t=E := by rw [es,ti]
  have p := edge_square_nonneg G.S.eP G.dr.left G.dp G.du
  have squareD : z*z=E-G.D^2 := CFC.sqrt_mul_sqrt_self _ p
  have ez : E*z=z := sqrt_fixed_left E (E-G.D^2) G.S.eP p.isSelfAdjoint (by rw [mul_sub,G.S.eP.isIdempotentElem.eq,pow_two,←mul_assoc,G.dr.left])
  have ze : z*E=z := by have sa : IsSelfAdjoint z := (CFC.sqrt_nonneg _).isSelfAdjoint; have se : IsSelfAdjoint E := G.S.eP.isSelfAdjoint; simpa only [star_mul,sa.star_eq,se.star_eq] using congrArg star ez
  have eq : (star t*z*t)*(star t*z*t)=E-G.X^2 := by
    calc _ = star t*(z*(t*star t)*z)*t := by simp only [mul_assoc]
         _ = star t*(E-G.D^2)*t := by rw [tf,ze,squareD]
         _ = E-star t*G.D^2*t := by rw [mul_sub,sub_mul,ht]
         _ = _ := by rw [←G.shift,pow_two,pow_two]; change E-star t*(G.D*G.D)*t=E-(star t*G.D*t)*(star t*G.D*t)
                     have hh : (star t*G.D*t)*(star t*G.D*t)=star t*(G.D*(t*star t)*G.D)*t := by simp only [mul_assoc]
                     rw [hh,tf,G.dr.right]
  have wrot : G.w=star t*z*t := by change CFC.sqrt (E-G.X^2)=_; rw [←eq,CFC.sqrt_mul_self _ (star_left_conjugate_nonneg (CFC.sqrt_nonneg (E-G.D^2)) t)]
  change G.w*star t=star t*z; rw [wrot,mul_assoc _ t,tf,mul_assoc,ze]

/-- The entry on a forward path edge is the restriction to its source level
of a single spectral weight. In particular it is not an arbitrary rectangular
coupling. -/
lemma lower_edge_entry (d0 : 0<d) (d1 : d≤1) (s : ℝ) {i j : M.toStarSubalgebra} (di : CornerInverse G.S.E (G.D+s • G.S.E) i d)
    (yi : CornerInverse G.S.F (G.Y+s • G.S.F) j d) (n : ℕ) : G.entry n (n+1) (star G.W*j*G.W₀)=
      G.atRoot (n+1) (CFC.sqrt (G.S.E-G.D^2)*i*G.w₀) := by
  rw [entry,G.mixed_shift d0 d1 s di yi,G.rotate_weight]; simp only [atRoot,entry,column,star_mul,mul_assoc]

lemma orbit_return {K : ℕ} (sum : ∑ i : Fin K,G.orbit i.val=G.S.E) : G.orbit K=G.m₀.root := by
  have s : ∑ n ∈ Finset.range K,G.orbit n=G.S.E := (Fin.sum_univ_eq_sum_range _ _).symm.trans sum
  have us := congrArg (fun z => G.T.val*z*star G.T.val) s
  have te : G.T.val*G.S.E=G.T.val := G.ti ▸ G.T.mul_initial
  have tf : G.T.val*star G.T.val=G.S.E := G.tf
  change G.T.val*(∑ n ∈ Finset.range K,G.orbit n)*star G.T.val=G.T.val*G.S.E*star G.T.val at us
  rw [Finset.mul_sum,Finset.sum_mul,te,tf] at us
  change ∑ n ∈ Finset.range K,G.orbit (n+1)=G.S.E at us
  have e := (Finset.sum_range_succ (fun n=>G.orbit n) K).symm.trans (Finset.sum_range_succ' (fun n=>G.orbit n) K)
  rw [s,us] at e; exact add_left_cancel e

lemma entry_offdiag {n m : ℕ} (h : G.orbit n*G.orbit m=0) (z : M.toStarSubalgebra) (comm : Commute (G.orbit m) z) : G.entry n m z=0 := by
  have r := G.column_fixed m; have v := G.column_fixed n
  have q (k : ℕ) : IsSelfAdjoint (G.orbit k) := (G.column_spec k).2.2.2 ▸ IsSelfAdjoint.mul_star_self _
  have f : star (G.column n)*G.orbit n=star (G.column n) := by simpa only [star_mul,(q n).star_eq] using congrArg star v
  have h' : star (G.column n)*G.orbit m=0 := by nth_rw 1 [←f]; rw [mul_assoc,h,mul_zero]
  calc G.entry n m z = star (G.column n)*(z*(G.orbit m*G.column m)) := by rw [r]; simp only [entry,mul_assoc]
       _ = star (G.column n)*G.orbit m*(z*G.column m) := by rw [←mul_assoc z,←comm.eq]; simp only [mul_assoc]
       _ = _ := by rw [h',zero_mul]

lemma weight_commutes {p : M.toStarSubalgebra} (pr : IsStarProjection p) (le : p≤G.S.E) (comm : Commute p G.D)
    (s : ℝ) (i : M.toStarSubalgebra) (di : CornerInverse G.S.E (G.D+s • G.S.E) i d) : Commute p (CFC.sqrt (G.S.E-G.D^2)*i*G.w₀) := by
  have e := (pr.le_iff_mul_eq_right G.S.eP).mp le; have e' := (pr.le_iff_mul_eq_left G.S.eP).mp le
  have ce : Commute p G.S.E := e'.trans e.symm
  have ci : i*p=p*i := rect_inverse_transport (Rect.mk e e') ((comm.add_right (ce.smul_right s)).eq) di di
  have re : Commute p G.w₀ := (comm.add_right ((Commute.one_right _).sub_right ce)).symm.cfc_real _ |>.symm
  exact ((corner_commute_sqrt ce comm).mul_right ci.symm).mul_right re

lemma mixed_entry {n m : ℕ} (d0 : 0<d) (d1 : d≤1) (s : ℝ) {i j : M.toStarSubalgebra} (di : CornerInverse G.S.E (G.D+s • G.S.E) i d)
    (yi : CornerInverse G.S.F (G.Y+s • G.S.F) j d) : G.entry n m (star G.W*j*G.W₀)=G.entry (n+1) m (CFC.sqrt (G.S.E-G.D^2)*i*G.w₀) := by
  rw [entry,G.mixed_shift d0 d1 s di yi,G.rotate_weight]; simp only [entry,column,star_mul,mul_assoc]

end SynchronousBinary.Six.Front.Geometry
