import SynchronousBinary.Six.Analysis.SixSourceCells

/-! The source clock columns follow the specified horizontal permutation, not a
newly chosen diagonalization; possible return-unitary freedom occurs only
after all K columns have been read. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix Finset
open scoped Classical ComplexOrder CStarAlgebra
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel}
variable {φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M} {π : Option I ≃ Option I} {x : I → Coeff N} {bit : Option I → Coeff N} {γ r d : ℝ}
namespace SourceClock
variable (S : SourceClock φ π x bit γ r d)
lemma roots : S.G.m₀.root=cell φ (.inl none) (.inl none) 1 ∧ S.G.m₁.root=cell φ (.inl (π none)) (.inl (π none)) 1 := by
  have id {a b t z : Coeff M} (h : a-b=t-z) (e : a=t) : b=z := by rw [e] at h; exact sub_right_inj.mp h
  obtain ⟨m,v,q,_⟩ := SitePair.canonical_matching φ (Equiv.refl _) x
  obtain ⟨m',v',q',_⟩ := SitePair.canonical_matching φ π x
  refine ⟨(id ?_ S.e).trans q,(id ?_ S.e).trans q'⟩
  · rw [←S.G.m₀.initial,←m.initial]; change star _ * S.G.m₀.v.val=star _*m.v.val; rw [S.unit₀,v]
  · rw [←S.G.m₁.initial,←m'.initial]; change star _ * S.G.m₁.v.val=star _*m'.v.val; rw [S.unit₁,v']

/-- T transports every non-return physical column, including columns with
operator coefficients. -/
lemma move_column (i : I) (j : Site I) (z : Coeff N) : S.G.T.val*cell φ (.inl (π (some i))) j z=cell φ (.inl (some i)) j z := by
  let w := cell φ (.inl (π (some i))) j z
  have fix : (S.G.S.E-S.G.m₁.root)*w=w := by
    rw [sub_mul,S.roots.2]; conv_lhs => lhs; rw [S.e]; dsimp only [w]; rw [hcol,one_mul]
    change _-φ _*φ _= _
    rw [←map_mul,single_mul_single_of_ne _ _ _ _ (by simp) _,map_zero,sub_zero]
  calc S.G.T.val*w = S.G.T.val*(S.G.S.E-S.G.m₁.root)*w := by rw [mul_assoc,fix]
       _ = _ := by rw [S.G.forward,S.unit₀,S.unit₁,mul_assoc]; dsimp only [w,cell]; rw [←map_mul,SitePair.lower_column,←map_star,←map_mul,SitePair.upper_column]; rfl

lemma physical_columns {K : ℕ} (site : Fin K → Option I) (root : ∀ i : Fin K,i.val=0 → site i=none)
    (notroot : ∀ i : Fin K,i.val≠0 → site i≠none) (move : ∀ i j : Fin K,i.val+1=j.val → π (site j)=site i) :
    ∀ i : Fin K,S.G.column i.val=cell φ (.inl (site i)) (.inl none) 1 := by
  rintro ⟨n,hn⟩; induction n with
  | zero => change S.G.m₀.root=_; rw [root _ rfl]; exact S.roots.1
  | succ n ih =>
    let i : Fin K := ⟨n,by omega⟩; let j : Fin K := ⟨n+1,hn⟩
    obtain ⟨a,ha⟩ : ∃ t,site j=some t := by cases e : site j with | none => exact (notroot j (by dsimp [j]; omega) e).elim | some t => exact ⟨t,rfl⟩
    have e : site i=π (some a) := (move i j rfl).symm.trans (congrArg π ha)
    change S.G.T.val*S.G.column n=cell φ (.inl (site j)) _ _
    rw [show S.G.column n=cell φ (.inl (site i)) (.inl none) 1 from ih i.isLt,e,ha,S.move_column]

lemma read_columns {K : ℕ} (site : Fin K → Option I) (columns : ∀ i,S.G.column i.val=cell φ (.inl (site i)) (.inl none) 1) (i : Fin K) :
    S.G.atRoot i.val S.G.D=cell φ (.inl none) (.inl none) (level x (site i)) ∧ S.G.atRoot i.val S.G.S.B=cell φ (.inl none) (.inl none) (bit (site i)) := by
  have r (f : Option I → Coeff N) : S.G.atRoot i.val (φ (horizontal f))=cell φ (.inl none) (.inl none) (f (site i)) := by
    change star (S.G.column i.val)*φ (horizontal f)*S.G.column i.val=_; rw [columns,mul_assoc,hcol,cell_star,star_one,mul_one,cell_mul,one_mul]
  exact ⟨S.base ▸ r _,S.digit ▸ r _⟩
end SourceClock
end SynchronousBinary.Six.Front

namespace SynchronousBinary.Six.Word
open Front
open scoped Classical
variable {N : FiniteModel} {K : ℕ} {z r d : ℝ} (P : Prepared N K z r d)

def Prepared.physicalSite (a : ℕ) (ak : a≤K) (i : Fin K) := P.index.symm ⟨position K a i.val,position_lt ak i.isLt⟩
lemma Prepared.physical_laws {a : ℕ} (ak : a≤K) (root : (P.index none).val+1=a) :
    let f := P.physicalSite a ak
    (∀ i : Fin K,i.val=0 → f i=none) ∧ (∀ i : Fin K,i.val≠0 → f i≠none) ∧ ∀ i j : Fin K,i.val+1=j.val → P.π (f j)=f i := by
  let f := P.physicalSite a ak
  have id (i : Fin K) : (P.index (f i)).val=position K a i.val := congrArg Fin.val (P.index.apply_symm_apply _)
  have pos : 0<a := by omega
  refine ⟨?_,?_,?_⟩
  · intro i e; apply P.index.injective; apply Fin.ext; rw [id,position,if_pos (by omega)]; omega
  · intro i ne h; have e := id i; change f i=none at h; rw [h] at e; dsimp only [position] at e; split_ifs at e <;> omega
  · intro i j next; apply P.index.injective; rw [P.successor]; apply Fin.ext; rw [id,finRotate_apply]
    let _ : NeZero K := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    rw [Fin.val_add]; change ((P.index (f j)).val+1%K)%K=_; rw [id]; dsimp only [position]; have K2 : 1<K := by omega
    rw [Nat.mod_eq_of_lt K2]; split_ifs <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega | rw [show K+a-1-j.val+1=K by omega,Nat.mod_self]; omega
end SynchronousBinary.Six.Word
