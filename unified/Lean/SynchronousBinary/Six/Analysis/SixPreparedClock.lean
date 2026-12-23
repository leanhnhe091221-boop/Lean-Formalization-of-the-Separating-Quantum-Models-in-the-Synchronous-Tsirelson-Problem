import SynchronousBinary.Six.Analysis.SixPVMLanes
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Reindex a finite closed level path so the common maximizing position is
literally the unpaired `none` site of the five-row source construction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Front Finset
open scoped CStarAlgebra ComplexOrder Classical

structure Prepared (N : FiniteModel) (K : ℕ) (γ r d : ℝ) where
  π : Option (Fin (K-1)) ≃ Option (Fin (K-1))
  index : Option (Fin (K-1)) ≃ Fin K
  x : Fin (K-1) → Coeff N
  bit : Option (Fin (K-1)) → Coeff N
  pos : ∀ i,0≤x i
  finite : ∀ i,(spectrum ℝ (x i)).Finite
  proj : ∀ i,IsStarProjection (bit i)
  range : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1
  comm : ∀ o,Commute (level x o) (bit o)
  recursion : ∀ o,level x (π.symm o)=γ • level x o-r • bit o
  successor : ∀ o,index (π o)=finRotate K (index o)

private lemma wrap {N : FiniteModel} {z b : ℕ → Coeff N} {γ r : ℝ} (K : ℕ) (close : z K=z 0) (rec : ∀ n,z n=γ • z (n+1)-r • b n) (i : Fin K) :
    z (i.val+1)=γ • z ((finRotate K i).val+1)-r • b (finRotate K i).val := by
  obtain _|k := K; · exact Fin.elim0 i
  obtain ⟨i,hi⟩ := i
  by_cases h : i<k
  · rw [finRotate_of_lt h]; exact rec (i+1)
  · have eq : i=k := by omega
    subst i; rw [finRotate_last',close]; exact rec 0

namespace Gluing
variable {γ M : ℝ} {I J : Type} [Fintype I] [Fintype J] {N : FiniteModel}
/-- The projection pair changes at a scalar seam; `x` is positive finite
spectrum with a common strictly positive lower bound over all sites. -/
theorem prepare (g : Gluing I J γ M) (F : Resolution I (Coeff N)) (E : Resolution J (Coeff N)) (i₀ : I) (j₀ : J)
    {K a : ℕ} (hK : 0<K) (hp : 0<a) (cap : a≤K) (m1 : 1<M) (bounds : ∀ i j n,n≤K → 0 < g.Y i j n ∧ g.Y i j n≤M)
    (one : ∀ i j,g.Y i j a=M) (end0 : ∀ i j,g.Y i j K=g.Y i j 0) (yb : ℝ) (common0 : ∀ i j,g.Y i j 0=yb) (δ : ℝ) (δ0 : 0<δ) :
    ∃ d : ℝ, 0<d ∧ d<1 ∧ d≤δ ∧ ∃ P : Prepared N K γ M⁻¹ d,
      (∀ o,level P.x o=g.X F E i₀ j₀ ((P.index o).val+1)) ∧ (∀ o,P.bit o=g.B F E i₀ j₀ (P.index o).val) ∧ (P.index none).val+1=a := by
  let z := g.X F E i₀ j₀; let b := g.B F E i₀ j₀
  let T := I × J × Fin (K+1); let v (p : T) := M⁻¹*g.Y p.1 p.2.1 p.2.2.val
  let p₀ : T := (i₀,j₀,⟨0,by omega⟩)
  obtain ⟨p,_,minval⟩ := (Finset.univ : Finset T).exists_min_image v ⟨p₀,mem_univ _⟩
  have mp : 0<M := zero_lt_one.trans m1
  have v0 (j : T) : 0<v j := mul_pos (inv_pos.mpr mp) (bounds j.1 j.2.1 _ (by omega)).1
  let d := (min (min 1 δ) (v p))/2
  have d0 : 0<d := half_pos (lt_min (lt_min zero_lt_one δ0) (v0 p)); have d1 : d<1 := by dsimp only [d]; linarith only [(min_le_left (min 1 δ) (v p)).trans (min_le_left 1 δ)]
  have range (i j n) (le : n≤K) : d≤M⁻¹*g.Y i j n ∧ M⁻¹*g.Y i j n≤1 := by
    let q : T := (i,j,⟨n,by omega⟩)
    have h : v p≤v q := minval q (mem_univ _)
    refine ⟨(show d≤v p by dsimp only [d]; linarith only [min_le_right (min 1 δ) (v p),v0 p]).trans h,?_⟩
    rw [mul_comm,←div_eq_mul_inv,div_le_one mp]; exact (bounds i j n le).2
  let rot := finCongr (Nat.sub_add_cancel hK : K-1+1=K)
  let root : Fin K := ⟨a-1,by omega⟩
  let e : Option (Fin (K-1)) ≃ Fin K := (finSuccEquiv' (rot.symm root)).symm.trans rot
  let π := (e.trans (finRotate K)).trans e.symm
  have eno : e none=root := by simp [e]
  let x (i : Fin (K-1)) := z ((e (some i)).val+1)
  let bit (o : Option (Fin (K-1))) := b (e o).val
  have id (o : Option (Fin (K-1))) : level x o=z ((e o).val+1) := by
    cases o with
    | some i => rfl
    | none => rw [eno,show root.val+1=a by dsimp [root]; omega]; change 1=g.X F E i₀ j₀ a; rw [g.constant F E i₀ j₀ one,inv_mul_cancel₀ mp.ne',one_smul]
  have close : z K=z 0 := by rw [show z K=(M⁻¹*yb) • 1 from g.constant F E i₀ j₀ (fun i j=>(end0 i j).trans (common0 i j))]; exact (g.constant F E i₀ j₀ common0).symm
  have ev (o) : e (π o)=finRotate K (e o) := e.apply_symm_apply _
  have next (o) := wrap K close (g.step_field F E i₀ j₀) (e o)
  let P : Prepared N K γ M⁻¹ d := ⟨π,e,x,bit,
    fun k=>g.nonneg F E i₀ j₀ (fun i j=> d0.le.trans (range i j ((e (some k)).val+1) (by omega)).1),
    fun k=>(g.spec F E i₀ j₀ (fun i j=>range i j ((e (some k)).val+1) (by omega))).1,
    fun o=>g.projections F E i₀ j₀ (e o).val,
    fun k=>(g.spec F E i₀ j₀ (fun i j=>range i j ((e (some k)).val+1) (by omega))).2,
    fun o=>id o ▸ g.compatible F E i₀ j₀ (e o).val,
    fun o=>by have h := next (π.symm o); rw [←ev (π.symm o),π.apply_symm_apply] at h; rw [id,id]; exact h,
    ev⟩
  exact ⟨d,d0,d1,by dsimp only [d]; linarith only [(min_le_left (min 1 δ) (v p)).trans (min_le_right 1 δ),δ0],P,id,fun _=>rfl,by change (e none).val+1=a; rw [eno]; dsimp only [root]; omega⟩
end Gluing
end SynchronousBinary.Six.Word
