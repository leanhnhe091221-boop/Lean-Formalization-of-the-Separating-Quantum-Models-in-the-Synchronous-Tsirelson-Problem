import SynchronousBinary.Six.Analysis.SixCodeLimit

/-! Under six-question equality, every strict lower threshold for the
fixed-distance, boundary-corrected interaction is exceeded by a genuine
finite matrix model. The comparison does not assert attainment of a limit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six
open Finset Filter Real Front MatrixAnalysis Path.BlockTrace Path.Sectors Path.Dispersion ClockIntegral
open scoped Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real Classical
variable {I J : Type} [Fintype I] [Fintype J]

def sourceLaw (B : FiniteModel) (F : Resolution I (Coeff B)) (E : Resolution J (Coeff B)) : PathLaw I J := by
  let : Nontrivial (Coeff B) := nontrivial_of_ne 0 1 (fun e=>by have h := congrArg B.trace e; simp [B.normalized] at h)
  exact ⟨Coeff B,B.trace,B.normalized,B.cyclic,F,E⟩
def finiteLaw (d : ℕ) (pos : 0<d) (F : Resolution I (CMatrix d)) (E : Resolution J (CMatrix d)) : PathLaw I J := by
  let : NeZero d := ⟨pos.ne'⟩
  exact ⟨CMatrix d,matrixState d,matrixState_one d pos,matrixState_cyclic d,F,E⟩

lemma Resolution.relabel_cancel {K : Type} [Fintype K] {A : Type} [CStarAlgebra A] (F : Resolution I A) (e : I≃K) : (F.relabel e.symm).relabel e=F := by cases F; simp [Resolution.relabel]

namespace Word.AuxLayout
variable [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ}

theorem fixed_distance_comparison (eq : qa (Fin 6)=qc (Fin 6)) (C : Codes l r) (U : AuxLayout l r) (lp : ∀ i,0<l i) (rp : ∀ j,0<r j)
    {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/8) (B : FiniteModel) (F : Resolution I (Coeff B)) (E : Resolution J (Coeff B)) (β : ℝ) (win : β<U.discrete θ (sourceLaw B F E)) :
    ∃ d : ℕ, ∃ pos : 0<d, ∃ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)), β<U.discrete θ (finiteLaw d pos F' E') := by
  let L := F.relabel C.left.symm; let V := E.relabel C.right.symm
  let i₀ := C.left (Classical.arbitrary I); let j₀ := C.right (Classical.arbitrary J)
  obtain ⟨seq,top⟩ := exists_frames eq C U i₀ j₀ B L V
  let S := sourceLaw B L V
  have src (f : Frame C U i₀ j₀ B L V) : Frame.law (C:=C) S=sourceLaw B F E := by dsimp [Frame.law,S,sourceLaw,L,V]; rw [Resolution.relabel_cancel,Resolution.relabel_cancel]
  let s := U.discrete θ (sourceLaw B F E); let b := (β+s)/2; have bs : b<s := by dsimp [b,s]; linarith only [win]
  have lim := Frame.code_limit seq top (fun _=>S) lp rp h0 hπ
  have el : Tendsto (fun n=>(seq n).raw S θ/(seq n).massUnit-(seq n).base θ) atTop (𝓝 s) := by
    have e := lim.add_const s; rw [zero_add] at e; apply e.congr; intro n; rw [src (seq n)]; change _-s+s=_; ring
  have good := (el.eventually (lt_mem_nhds bs)).and (Frame.eventually_small seq top)
  obtain ⟨N,start⟩ := eventually_atTop.mp good
  let f := fun n : ℕ=>seq (n+N); have ft : Tendsto (fun n=>(f n).m) atTop atTop := top.comp (tendsto_add_atTop_nat N)
  have low (n) := start (n+N) (by omega)
  have pick (n) : ∃ d : ℕ, ∃ pos : 0<d,∃ (F' : Resolution C.S (CMatrix d)) (E' : Resolution C.T (CMatrix d)), b<(f n).raw (finiteLaw d pos F' E') θ/(f n).massUnit-(f n).base θ := by
    have g := low n; change b<(f n).raw S θ/(f n).massUnit-(f n).base θ ∧ _ at g
    have mp := (f n).positive_mass g.2
    have srcHigh : (b+(f n).base θ)*(f n).massUnit<(f n).raw S θ := (lt_div_iff₀ mp).mp (by linarith only [g.1])
    obtain ⟨d,pos,L',V',hit⟩ := (f n).R.test θ _ srcHigh
    refine ⟨d,pos,L',V',?_⟩; have hit' : (b+(f n).base θ)*(f n).massUnit<(f n).raw (finiteLaw d pos L' V') θ := by simpa only [Frame.raw,finiteLaw,matrixState_real] using hit
    have p := (lt_div_iff₀ mp).mpr hit'; linarith only [p]
  choose d pos F' E' hit using pick
  let Q := fun n=>finiteLaw (d n) (pos n) (F' n) (E' n)
  have out := Frame.code_limit f ft Q lp rp h0 hπ
  have gap : 0<b-β := by dsimp [b,s]; linarith only [win]
  obtain ⟨n,hn⟩ := (out.eventually_lt_const gap).exists
  refine ⟨d n,pos n,(F' n).relabel C.left,(E' n).relabel C.right,?_⟩
  change (f n).raw (Q n) θ/(f n).massUnit-(f n).base θ-U.discrete θ (Frame.law (C:=C) (Q n))<b-β at hn
  change β<U.discrete θ (Frame.law (C:=C) (Q n)); exact (by linarith only [hn,hit n])
end Word.AuxLayout
end SynchronousBinary.Six
