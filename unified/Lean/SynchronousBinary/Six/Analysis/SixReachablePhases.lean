import SynchronousBinary.Six.Geometry.SixPhasePath
import SynchronousBinary.Shared.Projections.FiniteSpectralResolution
import SynchronousBinary.Shared.Analysis.TraceProjectionPositivity

/-! Finite sets of possible levels under the binary recursion. The projection
onto an entire level is used before it is known that the shifts of the root
reduce the digit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front.Geometry
open VonNeumannOrder ProjectionDifference
open scoped CStarAlgebra ComplexOrder
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
variable (G : Geometry M σ γ r d α)

def atom (s : ℝ) := G.S.E*(1-support M (G.D-s • G.S.E))
private lemma comm_atom {a : M.toStarSubalgebra} (sa : IsSelfAdjoint a) (de : Commute a G.D) (ce : Commute a G.S.E) (s : ℝ) : Commute a (G.atom s) :=
  ce.mul_right ((Commute.one_right _).sub_right (support_commute M _ _ sa (de.sub_right (ce.smul_right s))))
lemma atom_proj (s : ℝ) : IsStarProjection (G.atom s) := by
  have ed : Commute G.S.E G.D := G.dr.left.trans G.dr.right.symm
  exact proj_prod G.S.eP (support_isProjection M _).one_sub ((Commute.one_right _).sub_right (support_commute M _ _ G.S.eP.isSelfAdjoint (ed.sub_right ((Commute.refl _).smul_right s))))
lemma atom_spec (s : ℝ) (T : M.toStarSubalgebra) : G.atom s*T=T ↔ G.S.E*T=T ∧ G.D*T=s • T := by
  let H := G.D-s • G.S.E; let p := support M H
  have hs : IsSelfAdjoint H := G.dp.isSelfAdjoint.sub ((IsSelfAdjoint.all s).smul G.S.eP.isSelfAdjoint)
  have sp : IsStarProjection p := support_isProjection M _
  have hp : H*p=H := by simpa only [star_mul,hs.star_eq,sp.isSelfAdjoint.star_eq] using congrArg star (show p*H=H from support_mul M _)
  have ce : Commute G.S.E p := support_commute M _ _ G.S.eP.isSelfAdjoint ((show Commute G.S.E G.D from G.dr.left.trans G.dr.right.symm).sub_right ((Commute.refl _).smul_right s))
  have ep : G.S.E*G.atom s=G.atom s  := by change G.S.E*(G.S.E*(1-p))=G.S.E*(1-p); rw [←mul_assoc,G.S.eP.isIdempotentElem.eq]
  have z : H*G.atom s=0 := by change H*(G.S.E*(1-p))=0; rw [((Commute.one_right _).sub_right ce).eq,←mul_assoc,mul_sub,mul_one,hp,sub_self,zero_mul]
  constructor
  · intro e; have et : G.S.E*T=T := by nth_rw 1 [←e]; rw [←mul_assoc,ep,e]
    refine ⟨et,?_⟩; have h : H*T=0 := by rw [←e,←mul_assoc,z,zero_mul]
    simpa only [H,sub_mul,smul_mul_assoc,et,sub_eq_zero] using h
  · rintro ⟨et,dt⟩; have h := support_mul_zero M H T hs (by dsimp [H]; rw [sub_mul,smul_mul_assoc,et,dt,sub_self]); change p*T=0 at h
    change (G.S.E*(1-p))*T=T; rw [mul_assoc,sub_mul,one_mul,h,sub_zero,et]
lemma atom_eigen (s : ℝ) : G.S.E*G.atom s=G.atom s ∧ G.D*G.atom s=s • G.atom s := ((G.atom_spec s _).mp (G.atom_proj s).isIdempotentElem.eq)
lemma atom_orth {s t : ℝ} (ne : s≠t) : G.atom s*G.atom t=0 := distinct_eigen_orth G.dp.isSelfAdjoint (G.atom_proj s).isSelfAdjoint (G.atom_eigen s).2 (G.atom_eigen t).2 ne

def band (S : Finset ℝ) := ∑ s∈S,G.atom s
lemma band_atom {s : ℝ} {S : Finset ℝ} (hs : s∈S) : G.band S*G.atom s=G.atom s := by
  classical
  rw [band,Finset.sum_mul,Finset.sum_eq_single s]
  · exact (G.atom_proj s).isIdempotentElem.eq
  · intro j _ ne; exact G.atom_orth ne
  · exact fun h=>(h hs).elim
lemma band_fix {s : ℝ} {S : Finset ℝ} (hs : s∈S) {T : M.toStarSubalgebra} (horiz : G.S.E*T=T) (eigen : G.D*T=s • T) : G.band S*T=T := by
  have h := (G.atom_spec s T).mpr ⟨horiz,eigen⟩; nth_rw 1 [←h]; rw [←mul_assoc,G.band_atom hs,h]
lemma band_proj (S : Finset ℝ) : IsStarProjection (G.band S) := by
  classical
  constructor
  · change G.band S*(∑ s∈S,G.atom s)=_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s hs=>G.band_atom hs)
  · change star (∑ s∈S,G.atom s)=_; rw [star_sum]; exact Finset.sum_congr rfl (fun s _=>(G.atom_proj s).isSelfAdjoint.star_eq)
lemma band_le (S : Finset ℝ) : G.band S≤G.S.E := (G.band_proj S).le_of_mul_eq_right G.S.eP (by
  rw [band,Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _=>(G.atom_eigen s).1))
lemma band_orth {S T : Finset ℝ} (h : Disjoint S T) : G.band S*G.band T=0 := by
  classical
  unfold band; rw [Finset.sum_mul]; apply Finset.sum_eq_zero; intro s hs; rw [Finset.mul_sum]
  exact Finset.sum_eq_zero (fun t ht=>G.atom_orth (fun eq=>Finset.disjoint_left.mp h hs (eq.symm ▸ ht)))
lemma band_commute {Z : M.toStarSubalgebra} (sa : IsSelfAdjoint Z) (de : Commute Z G.D) (ce : Commute Z G.S.E) (S : Finset ℝ) : Commute Z (G.band S) := by
  change Z*(∑ s∈S,G.atom s)=(∑ s∈S,G.atom s)*Z; rw [Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _=>(G.comm_atom sa de ce s).eq)

/-- The shift of each entire level subspace is contained in the sum of its two
possible successors. No commutation of B with the transported root is used. -/
theorem band_transition (com : Commute G.D G.S.B) (S T : Finset ℝ)
    (cover : ∀ s∈S,γ*s∈T ∧ γ*s-r∈T) : G.band T*(G.T.val*G.band S)=G.T.val*G.band S := by
  have et : G.S.E*G.T.val=G.T.val := G.tf ▸ G.T.final_mul
  have ts : G.D*G.T.val=G.T.val*G.X := by rw [←G.shift]; simp only [←mul_assoc,show G.T.val*star G.T.val=G.S.E from G.tf,G.dr.left]
  have forDigit (s c : ℝ) (h : γ*s-r*c∈T) (z : M.toStarSubalgebra) (dz : G.D*z=s • z) (bz : G.S.B*z=c • z) : G.band T*(G.T.val*z)=G.T.val*z := by
    have xz : G.X*z=(γ*s-r*c) • z := by rw [G.recursion,sub_mul,smul_mul_assoc,smul_mul_assoc,dz,bz,smul_smul,smul_smul,sub_smul]
    exact G.band_fix h (by rw [←mul_assoc,et]) (by rw [←mul_assoc,ts,mul_assoc,xz,mul_smul_comm])
  have step (s : ℝ) (hs : s∈S) : G.band T*(G.T.val*G.atom s)=G.T.val*G.atom s := by
    let e := G.atom s
    have split : G.S.P*e+G.S.B*e=e := by rw [←add_mul,show G.S.P+G.S.B=G.S.E from sub_add_cancel ..]; exact (G.atom_eigen s).1
    have dp : Commute G.D G.S.P := (show Commute G.D G.S.E from G.dr.right.trans G.dr.left.symm).sub_right com
    have dz (p : M.toStarSubalgebra) (comm : Commute G.D p) : G.D*(p*e)=s • (p*e) := by rw [←mul_assoc,comm.eq,mul_assoc,(G.atom_eigen s).2,mul_smul_comm]
    have l := forDigit s 0 (by simpa using (cover s hs).1) (G.S.P*e) (dz _ dp) (by rw [←mul_assoc,G.S.bp,zero_mul,zero_smul])
    have u := forDigit s 1 (by simpa using (cover s hs).2) (G.S.B*e) (dz _ com) (by rw [←mul_assoc,G.S.bP.isIdempotentElem.eq,one_smul])
    change G.band T*(G.T.val*e)=G.T.val*e; rw [←split]; simp only [mul_add,l,u]
  unfold band; rw [Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_congr rfl (fun s hs=>step s hs)

/-- The translates of the specified unpaired root. It is *not* assumed a priori
that this is the full eigenspace at one. -/
def orbit : ℕ → M.toStarSubalgebra
  | 0 => G.m₀.root
  | n+1 => G.T.val*orbit n*star G.T.val

lemma orbit_spec (tr : ∀ x y,σ (x*y)=σ (y*x)) (n : ℕ) : IsStarProjection (G.orbit n) ∧ G.orbit n≤G.S.E ∧ G.trace (G.orbit n)=α := by
  induction n with
  | zero => exact ⟨G.m₀.hp,G.m₀.le,G.trace₀⟩
  | succ n ih =>
    obtain ⟨pr,le,me⟩ := ih; let q := G.orbit n; let U := G.T.val
    have sq : star q=q := pr.isSelfAdjoint.star_eq
    have left : G.S.E*q=q := (pr.le_iff_mul_eq_right G.S.eP).mp le
    have ti : star U*U=G.S.E := G.ti; have tf : G.S.E*U=U := G.tf ▸ G.T.final_mul
    have pp : IsStarProjection (U*q*star U) := by
      refine ⟨?_,?_⟩
      · change (U*q*star U)*(U*q*star U)=U*q*star U
        calc _ = U*(q*(star U*U)*q)*star U := by simp only [mul_assoc]
             _ = _ := by rw [ti,(pr.le_iff_mul_eq_left G.S.eP).mp le,pr.isIdempotentElem.eq]
      · change star (U*q*star U)=U*q*star U; simp only [star_mul,star_star,sq,mul_assoc]
    refine ⟨pp,pp.le_of_mul_eq_right G.S.eP (by rw [←mul_assoc,←mul_assoc,tf]),?_⟩
    have cyc := congrArg Complex.re (tr (U*q) (star U)); rw [←mul_assoc,ti,left] at cyc; exact cyc.trans me

/-- A scalar binary reachability set, containing all possible levels at a
phase, whether or not the digits at distinct times commute. -/
def reachable (γ r : ℝ) : ℕ → Finset ℝ
  | 0 => {1}
  | n+1 => ((reachable γ r n).image (fun s=>γ*s)) ∪ ((reachable γ r n).image (fun s=>γ*s-r))

lemma orbit_in_band (com : Commute G.D G.S.B) (n : ℕ) : G.band (reachable γ r n)*G.orbit n=G.orbit n := by
  induction n with
  | zero => exact G.band_fix (by simp [reachable] : (1:ℝ)∈reachable γ r 0) ((G.m₀.hp.le_iff_mul_eq_right G.S.eP).mp G.m₀.le) (by simpa only [orbit,one_smul] using G.m₀.at_one)
  | succ n ih =>
    let Q := G.band (reachable γ r (n+1)); let P := G.band (reachable γ r n); let z := G.orbit n; let U := G.T.val
    have hb : Q*(U*P)=U*P := G.band_transition com _ _ (fun s hs=>⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)⟩)
    change Q*(U*z*star U)=U*z*star U
    calc _ = Q*(U*P)*z*star U := by simp only [mul_assoc]; rw [←mul_assoc P,ih]
         _ = _ := by rw [hb,mul_assoc U,ih]

/-- Disjoint finite scalar reachability sets and the measured root mass force
all phase projections. Their reduction of the digit is a *conclusion*. -/
theorem recover_phases (tr : ∀ x y,σ (x*y)=σ (y*x)) (faith : ∀ x,σ (star x*x)=0 → x=0) (com : Commute G.D G.S.B) (K : ℕ) (hK : 2≤K)
    (mass : (K:ℝ)*α=(1+α)/2) (sep : ∀ i j : Fin K,i≠j → Disjoint (reachable γ r i.val) (reachable γ r j.val)) :
    ∃ ph : G.Phases (Fin K), (∀ i,ph.q i=G.orbit i.val) ∧ ∀ i,ph.q i=G.band (reachable γ r i.val) := by
  classical
  let τ := G.trace; let E := G.S.E; let B := G.S.B; let U := G.T.val
  let O (i : Fin K) := G.orbit i.val; let Q (i : Fin K) := G.band (reachable γ r i.val)
  have op (i) := (G.orbit_spec tr (i:Fin K).val).1; have qp (i) := G.band_proj (reachable γ r (i:Fin K).val)
  have oq (i : Fin K) : O i≤Q i := (op i).le_of_mul_eq_right (qp i) (G.orbit_in_band com i.val)
  have mort (i j : Fin K) (h : i≠j) : Q i*Q j=0 := G.band_orth (sep i j h)
  have small (i : Fin K) : Q i≤E := G.band_le _
  have sp : IsStarProjection (∑ i,Q i) := FiniteSpectral.sum_projection Q qp mort Finset.univ
  have sle : (∑ i,Q i)≤E := sp.le_of_mul_eq_right G.S.eP (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _=> ((qp i).le_iff_mul_eq_right G.S.eP).mp (small i)))
  have mono {x y : M.toStarSubalgebra} (le : x≤y) : τ x≤τ y := (Complex.le_def.mp (σ.monotone le)).1
  have rf (x : M.toStarSubalgebra) (z : τ (star x*x)=0) : x=0 := by
    apply faith; apply Complex.ext; exact z; exact (Complex.nonneg_iff.mp (σ.map_nonneg (star_mul_self_nonneg x))).2.symm
  have om (i : Fin K) : τ (O i)=α := (G.orbit_spec tr i.val).2.2
  have qm (i : Fin K) : α≤τ (Q i) := om i ▸ mono (oq i)
  have total : (∑ i : Fin K,α)=(1+α)/2 := by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using mass
  have tq : (∑ i,τ (Q i))=τ E := le_antisymm (by rw [←map_sum]; exact mono sle) (by have me : τ E=(1+α)/2 := G.eMass; rw [me,←total]; exact Finset.sum_le_sum (fun i _=>qm i))
  have sumQ : (∑ i,Q i)=E := MatrixAnalysis.eq_of_le_of_faithful_trace τ rf _ _ sle (by rwa [map_sum])
  have sum0 : ∑ i, (τ (Q i)-α)=0 := by rw [Finset.sum_sub_distrib,tq,total]; exact sub_eq_zero.mpr G.eMass
  have idq (i : Fin K) : O i=Q i := MatrixAnalysis.eq_of_le_of_faithful_trace τ rf _ _ (oq i) (by
    rw [om]; exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sub_nonneg.mpr (qm i))).mp sum0 i (Finset.mem_univ i))).symm)
  have ortho {n m : ℕ} (hn : n<K) (hm : m<K) (ne : n≠m) : G.orbit n*G.orbit m=0 := by
    let i : Fin K := ⟨n,hn⟩; let j : Fin K := ⟨m,hm⟩; change O i*O j=0; rw [idq,idq]; exact mort i j (fun h=>ne (congrArg Fin.val h))
  have edge (n : ℕ) : G.orbit (n+1)*U=U*G.orbit n := by
    change (U*G.orbit n*star U)*U=_; rw [mul_assoc _ (star U),show star U*U=E from G.ti,mul_assoc,((G.orbit_spec tr n).1.le_iff_mul_eq_left G.S.eP).mp (G.orbit_spec tr n).2.1]
  have noLoop (i : Fin K) : O i*star U*O i=0 := by
    obtain ⟨n,hn⟩ := i; change G.orbit n*star U*G.orbit n=0
    have z : G.orbit n*U*G.orbit n=0 := by
      cases n with
      | zero => rw [mul_assoc,←edge,←mul_assoc,ortho hn (by omega) (by decide : 0≠1),zero_mul]
      | succ n => rw [edge,mul_assoc,ortho (by omega) hn (by omega : n≠n+1),mul_zero]
    simpa only [star_mul,(G.orbit_spec tr n).1.isSelfAdjoint.star_eq,mul_assoc,star_zero] using congrArg star z
  have ce : Commute G.D E := G.dr.right.trans G.dr.left.symm
  have be : Commute B E := G.S.be.trans G.S.eb.symm
  refine ⟨⟨O,op,fun i=>idq i ▸ small i,?_,?_,?_,noLoop⟩,fun _=>rfl,idq⟩
  · simpa only [idq] using sumQ
  · intro i; rw [idq]; exact (G.band_commute G.dp.isSelfAdjoint (Commute.refl _) ce _).symm
  · intro i; rw [idq]; exact (G.band_commute G.S.bP.isSelfAdjoint com.symm be _).symm

/-- Every real level reached after n transitions differs from γⁿ by r times
an element of the ring generated by γ over the integers. -/
lemma reachable_residue (R : Subring ℝ) (mem : γ∈R) (n : ℕ) {s : ℝ} (hs : s∈reachable γ r n) : ∃ z∈R,s=γ^n-r*z := by
  induction n generalizing s with
  | zero => have e : s=1 := by simpa [reachable] using hs
            exact ⟨0,R.zero_mem,by simp [e]⟩
  | succ n ih =>
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h; obtain ⟨z,hz,eq⟩ := ih hw
      exact ⟨γ*z,R.mul_mem mem hz,by rw [eq,pow_succ]; ring⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h; obtain ⟨z,hz,eq⟩ := ih hw
      exact ⟨γ*z+1,R.add_mem (R.mul_mem mem hz) R.one_mem,by rw [eq,pow_succ]; ring⟩

lemma disjoint_of_residues (R : Subring ℝ) (mem : γ∈R) {i j : ℕ} (sep : ∀ z∈R,γ^i-γ^j≠r*z) : Disjoint (reachable γ r i) (reachable γ r j) := by
  rw [Finset.disjoint_left]; intro s hs ht
  obtain ⟨a,ha,ea⟩ := reachable_residue R mem i hs; obtain ⟨b,hb,eb⟩ := reachable_residue R mem j ht
  exact sep (a-b) (R.sub_mem ha hb) (by linarith only [ea,eb])

end SynchronousBinary.Six.Front.Geometry
