import SynchronousBinary.Six.Analysis.SixLabelCheckpoints

/-! Extract two possibly noncommuting PVMs inside a single corner.  A checkpoint
identifies a label; all other edge observables depending only on that label
are then recovered by summing the checkpoint projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Flow.Chain
open Finset
open scoped Classical
variable {I J A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A] {K : ℕ} {γ r : ℝ}
variable (C : Chain A K γ r)

theorem split_forced (i₀ : I) (j₀ : J) (X B : I → J → ℕ → ℝ) (right : ℕ → Prop) (rn : r≠0)
    (paths : ∀ f,C.Legal f → ∃ i j,∀ n<K,f n=X i j n ∧ readBit γ r (f n) (f (n+1))=B i j n)
    (hL hR : ℕ) (lK : hL<K) (rK : hR<K) (leftID : ∀ i j i' j',X i j hL=X i' j' hL ↔ i=i') (rightID : ∀ i j i' j',X i j hR=X i' j' hR ↔ j=j')
    (side : ∀ i j n,n<K → (right n → X i j n=X i₀ j n ∧ B i j n=B i₀ j n) ∧ (¬right n → X i j n=X i j₀ n ∧ B i j n=B i j₀ n)) :
    ∃ (L : CornerPVM C.root I) (R : CornerPVM C.root J),∀ n<K,
      C.level n=(if right n then R.field (fun j=>X i₀ j n) else L.field (fun i=>X i j₀ n)) ∧
      C.digit n=(if right n then R.field (fun j=>B i₀ j n) else L.field (fun i=>B i j₀ n)) := by
  let _ : Nonempty I := ⟨i₀⟩; let _ : Nonempty J := ⟨j₀⟩
  let l i := X i j₀ hL; let q j := X i₀ j hR
  let T := Function.invFun l; let U := Function.invFun q
  have li (i j) : T (X i j hL)=i := by rw [(leftID i j i j₀).mpr rfl]; exact Function.leftInverse_invFun (fun a b e=>(leftID a j₀ b j₀).mp e) i
  have ri (i j) : U (X i j hR)=j := by rw [(rightID i j i₀ j).mpr rfl]; exact Function.leftInverse_invFun (fun a b e=>(rightID i₀ a i₀ b).mp e) j
  refine ⟨(C.row hL).measurement T,(C.row hR).measurement U,?_⟩; intro n nk
  rw [←C.edge_level n,←C.edge_bit nk rn]; by_cases e : right n
  · simp only [if_pos e]; constructor
    · apply C.forced nk rK.le; intro f hf; obtain ⟨i,j,p⟩ := paths f hf; rw [(p hR rK).1,ri]; exact (p n nk).1.trans ((side i j n nk).1 e).1
    · apply C.forced nk rK.le; intro f hf; obtain ⟨i,j,p⟩ := paths f hf; rw [(p hR rK).1,ri]; exact (p n nk).2.trans ((side i j n nk).1 e).2
  · simp only [if_neg e]; constructor
    · apply C.forced nk lK.le; intro f hf; obtain ⟨i,j,p⟩ := paths f hf; rw [(p hL lK).1,li]; exact (p n nk).1.trans ((side i j n nk).2 e).1
    · apply C.forced nk lK.le; intro f hf; obtain ⟨i,j,p⟩ := paths f hf; rw [(p hL lK).1,li]; exact (p n nk).2.trans ((side i j n nk).2 e).2

end SynchronousBinary.Six.Flow.Chain
namespace SynchronousBinary.Six.Word
open Finset Flow Front
open scoped Classical
variable {I J A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]

/-- The actual entries of the competing path, evaluated against the two PVMs
in its unpaired root. `p+1` is the incoming level and `p` its deleted digit. -/
def RootLabels {K : ℕ} {z M : ℝ} (C : Chain A K z M⁻¹) (i₀ : I) (j₀ : J) (a c : ℕ) (y : ℝ) (s : I → J → Fin 8 → Finset ℕ) : Prop :=
  ∃ (L : CornerPVM C.root I) (R : CornerPVM C.root J),∀ n<K,
    let p := position K a n; let x := fun i j=>M⁻¹*backwards (pack (s i j)) z y (p+1)
    let b := fun i j=>if p∈pack (s i j) then (1:ℝ) else 0
    C.level n=(if p<8*c then R.field (fun j=>x i₀ j) else L.field (fun i=>x i j₀)) ∧
    C.digit n=(if p<8*c then R.field (fun j=>b i₀ j) else L.field (fun i=>b i j₀))

/-- Prove operator recovery using the decoded scalar profiles only for legal
graph walks. No commutation between left and right fields is inferred. -/
theorem root_labels {K a : ℕ} (ak : a≤K) {z M y : ℝ} (z1 : 1<z) (mp : M≠0) (C : Chain A K z M⁻¹)
    (R : J → Finset ℕ) (L : I → Finset ℕ) (pulse mask : Finset ℕ) (c rcut lcut : ℕ) (i₀ : I) (j₀ : J)
    (rc : rcut≤c) (lc : c≤lcut) (rp0 : 0<rcut) (cq : 8*lcut≤a) (early : ∀ j,R j⊆range c) (late : ∀ i,∀ k∈L i,c≤k)
    (rp : J → ℕ) (lp : I → ℕ) (ri : Function.Injective rp) (li : Function.Injective lp) (rh : ∀ j,R j\range rcut={rp j}) (lh : ∀ i,L i\range lcut={lp i})
    (right : ∀ i j,packet (R i) (z^8)=packet (R j) (z^8)) (left : ∀ i j,packet (L i) (z^8)=packet (L j) (z^8)) :
    let s := fun i j=>eightRows (R j) (L i) pulse mask
    (∀ f,C.Legal f → ∃ i j,∀ n<K, f n=M⁻¹*backwards (pack (s i j)) z y (position K a n+1) ∧
      Chain.readBit z M⁻¹ (f n) (f (n+1))=if position K a n∈pack (s i j) then 1 else 0) → RootLabels C i₀ j₀ a c y s := by
  let s := fun i j=>eightRows (R j) (L i) pulse mask
  let p := position K a; let X := fun i j n=>M⁻¹*backwards (pack (s i j)) z y (p n+1); let B := fun i j n=>if p n∈pack (s i j) then (1:ℝ) else 0
  let l := a-8*lcut; let r := a-8*rcut
  have lb : l<K := by dsimp [l]; omega
  have rb : r<K := by dsimp [r]; omega
  have atCut (q : ℕ) (g : 0<q) (early : 8*q≤a) : p (a-8*q)+1=8*q := by dsimp [p,position]; rw [if_pos (by omega)]; omega
  have ids := label_checkpoints R L pulse mask c rcut lcut rc lc early late rp lp ri li rh lh (y := y) z1 mp right left
  dsimp only; intro paths
  have leftId (i : I) (j : J) (i' : I) (j' : J) : X i j l=X i' j' l ↔ i=i' := by
    dsimp only [X,l]; rw [atCut _ (by omega) cq]; exact ids.2 ..
  have rightId (i : I) (j : J) (i' : I) (j' : J) : X i j r=X i' j' r ↔ j=j' := by
    dsimp only [X,r]; rw [atCut _ rp0 (by omega)]; exact ids.1 ..
  obtain ⟨F,E,fields⟩ := C.split_forced i₀ j₀ X B (fun n=>p n<8*c) (inv_ne_zero mp) paths l r lb rb leftId rightId (by
    intro i j n _; have e := one_side R L pulse mask c (p n) z y early late right i i₀ j j₀
    have convertBit (i' : I) (j' : J) (h : p n∈pack (s i j) ↔ p n∈pack (s i' j')) : B i j n=B i' j' n := by
      dsimp only [B]; by_cases v : p n∈pack (s i j)
      · rw [if_pos v,if_pos (h.mp v)]
      · rw [if_neg v,if_neg (fun e=>v (h.mpr e))]
    exact ⟨fun h=>⟨congrArg (M⁻¹*·) (e.1 h).1,convertBit _ _ (e.1 h).2⟩,fun h=>⟨congrArg (M⁻¹*·) (e.2 (le_of_not_gt h)).1,convertBit _ _ (e.2 (le_of_not_gt h)).2⟩⟩)
  refine ⟨F,E,?_⟩; intro n hn; have e := fields n hn
  by_cases side : position K a n<8*c
  · simpa only [s,X,B,p,if_pos side] using e
  · simpa only [s,X,B,p,if_neg side] using e
end SynchronousBinary.Six.Word
