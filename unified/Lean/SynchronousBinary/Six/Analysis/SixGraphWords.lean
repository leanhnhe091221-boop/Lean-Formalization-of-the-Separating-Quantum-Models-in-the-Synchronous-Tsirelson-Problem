import SynchronousBinary.Six.Analysis.SixCheckpointPVM
import SynchronousBinary.Six.Analysis.SixRoundReadings

/-! Exact scalar readings of a root-to-root walk, including the chronological
reversal. A reference word with a rotated origin must be read at that origin;
equality at a rotated root does not assert equality at every unrelated cut. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Flow.Chain
open Finset Front SynchronousBinary.Six.Word
open scoped Classical
variable {A : Type*} [CStarAlgebra A] {K : ℕ} {γ r : ℝ} (C : Chain A K γ r)

def bits (_C : Chain A K γ r) (f : ℕ → ℝ) := (range K).filter (fun j=>readBit γ r (f (K-1-j)) (f (K-1-j+1))=1)
lemma bits_range (f) : C.bits f⊆range K := filter_subset ..
lemma bit_at {f : ℕ → ℝ} {n : ℕ} (h : n<K) : (if K-1-n∈C.bits f then (1:ℝ) else 0)=readBit γ r (f n) (f (n+1)) := by
  have e : K-1-(K-1-n)=n := by omega
  simp only [bits,mem_filter,mem_range,show K-1-n<K by omega,e,true_and,readBit]; split_ifs <;> simp_all

lemma with_node {n : ℕ} (nk : n≤K) {s : ℝ} (ne : C.node n s≠0) : ∃ f,C.Legal f ∧ f n=s := by
  have h : C.node n s*C.node n s≠0 := by rw [((C.row n).proj s).isIdempotentElem.eq]; exact ne
  obtain ⟨f,hit,atN,_⟩ := C.witness_of_overlap nk nk h; exact ⟨f,hit,atN⟩
lemma occupied_at {f : ℕ → ℝ} (path : C.Legal f) (kp : 0<K) {n : ℕ} (le : n≤K) : C.node n (f n)≠0 := by
  rcases le.eq_or_lt with rfl|lt
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'; exact C.link_target (path l (Nat.zero_le _) (by omega))
  · exact C.link_source (path n (Nat.zero_le _) lt)
lemma endpoint (n : ℕ) {s : ℝ} (ne : C.node n s≠0) (eq : C.level n=C.root) : s=1 := by
  have ev := (C.row n).eigen s; change C.level n*C.node n s=s • C.node n s at ev
  rw [eq,(C.row n).left] at ev
  have h : (s-1) • C.node n s=0 := by rw [sub_smul,one_smul,←ev,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right ne)
lemma path_step {f : ℕ → ℝ} (hf : C.Legal f) {n : ℕ} (nk : n<K) (rn : r≠0) : f (n+1)=γ*f n-r*readBit γ r (f n) (f (n+1)) := by
  obtain ⟨_,h⟩ := (C.transitions n nk).bit _ _ (hf n (Nat.zero_le _) nk); rcases h with ⟨_,e⟩|⟨_,e⟩
  · rw [readBit,if_neg (by intro h; apply rn; linarith : f (n+1)≠γ*f n-r),mul_zero,sub_zero,e]
  · rw [readBit,if_pos e,mul_one]; exact e

/-- Scaled physical levels have unique values given the root word, even on
a graph path whose successive projections do not have a common intersection. -/
theorem word_readout {M : ℝ} (m0 : M≠0) (rM : r=M⁻¹) (gp : γ≠0) (kp : 0<K) {f : ℕ → ℝ} (hf : C.Legal f) :
    (∀ n≤K,M*f n=Word.backwards (C.bits f) γ M (K-n)) ∧ Word.packet (C.bits f) γ=(γ^K-1)*M := by
  have root := C.endpoint 0 (C.occupied_at hf kp (Nat.zero_le _)) C.start
  have end' := C.endpoint K (C.occupied_at hf kp le_rfl) C.finish
  have back (l : ℕ) (le : l≤K) : M*f (K-l)=backwards (C.bits f) γ M l := by
    induction l with
    | zero => rw [Nat.sub_zero,end',mul_one,backwards_zero]
    | succ t ih =>
      let j := K-(t+1); have jk : j<K := by dsimp [j]; omega
      have ej : j+1=K-t := by dsimp [j]; omega
      have h := congrArg (M*·) (C.path_step hf jk (rM ▸ inv_ne_zero m0)); change M*f (j+1)=M*(γ*f j-r*_) at h
      rw [←C.bit_at (f := f) jk,show K-1-j=t by dsimp [j]; omega,mul_sub,mul_left_comm M γ,←mul_assoc M r,show M*r=1 by rw [rM,mul_inv_cancel₀ m0],one_mul,ej,ih (by omega)] at h
      have br := backwards_step (C.bits f) gp M t
      apply mul_left_cancel₀ gp; exact sub_left_injective (h.symm.trans br)
  refine ⟨fun n hn=>by simpa only [Nat.sub_sub_self hn] using back (K-n) (Nat.sub_le _ _),?_⟩
  have endEq := back K le_rfl; rw [Nat.sub_self,root,mul_one,backwards,prefixValue,inter_eq_left.mpr (C.bits_range _)] at endEq
  have e := (eq_div_iff (pow_ne_zero _ gp)).mp endEq; linarith only [e]

end SynchronousBinary.Six.Flow.Chain
