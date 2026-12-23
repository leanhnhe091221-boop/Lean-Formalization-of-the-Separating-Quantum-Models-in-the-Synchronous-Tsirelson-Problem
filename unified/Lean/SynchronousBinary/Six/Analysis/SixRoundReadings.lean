import SynchronousBinary.Six.Analysis.SixPackedWords

/-! Finite periodic binary readings. The first pulse bit is a possible
rotation of the chronological origin, not an extra datum in the congruence
argument. The common origin and its translations are computed explicitly. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial
open scoped Polynomial Classical

def prefixValue (b : Finset ℕ) (z : ℝ) (n : ℕ) := packet (b∩range n) z
lemma prefix_succ (b : Finset ℕ) (z : ℝ) (n : ℕ) : prefixValue b z (n+1)=prefixValue b z n+z^n*(if n∈b then 1 else 0) := by
  by_cases mem : n∈b
  · have eq : b∩range (n+1)=insert n (b∩range n) := by ext i; simp only [mem_inter,mem_range,mem_insert]; by_cases e : i=n <;> simp_all <;> omega
    rw [prefixValue,eq,packet,sum_insert (by simp),if_pos mem,mul_one,add_comm]; rfl
  · have eq : b∩range (n+1)=b∩range n := by ext i; simp only [mem_inter,mem_range]; by_cases e : i=n <;> simp_all <;> omega
    rw [prefixValue,eq,if_neg mem,mul_zero,add_zero]; rfl

/-- n counts remaining sites backwards from the return. -/
def backwards (b : Finset ℕ) (z y : ℝ) (n : ℕ) := (y+prefixValue b z n)/z^n
lemma backwards_zero (b : Finset ℕ) (z y : ℝ) : backwards b z y 0=y := by simp [backwards,prefixValue,packet]
lemma backwards_step (b : Finset ℕ) {z : ℝ} (nz : z≠0) (y : ℝ) (n : ℕ) :
    backwards b z y n=z*backwards b z y (n+1)-(if n∈b then 1 else 0) := by
  simp only [backwards,prefix_succ,pow_succ]; field_simp; ring
lemma backwards_end (b : Finset ℕ) (z y : ℝ) (K : ℕ) (nz : z≠0) (subset : b⊆range K) (first : (z^K-1)*y=packet b z) : backwards b z y K=y := by
  rw [backwards,prefixValue,Finset.inter_eq_left.mpr subset,←first]; apply (div_eq_iff (pow_ne_zero _ nz)).mpr; ring

def chronological (b : Finset ℕ) (K : ℕ) (z y : ℝ) (i : ℕ) := backwards b z y (K-i)
lemma chronological_step (b : Finset ℕ) {K i : ℕ} (lt : i<K) {z : ℝ} (nz : z≠0) (y : ℝ) :
    chronological b K z y (i+1)=z*chronological b K z y i-(if K-1-i∈b then 1 else 0) := by
  have e := backwards_step b nz y (K-1-i)
  change backwards b z y (K-(i+1))=z*backwards b z y (K-i)-_
  rw [show K-(i+1)=K-1-i by omega]; rwa [show K-1-i+1=K-i by omega] at e

lemma chronological_class (b : Finset ℕ) {K : ℕ} {z y : ℝ} (nz : z≠0) (subset : b⊆range K) (first : (z^K-1)*y=packet b z) :
    ∀ i≤K, chronological b K z y i-z^i*y∈valueRing z := by
  intro i; induction i with
  | zero => intro _; simp only [chronological,Nat.sub_zero,backwards_end b z y K nz subset first,pow_zero,one_mul,sub_self]; exact (valueRing z).zero_mem
  | succ i ih =>
    intro hi; rw [chronological_step b (by omega) nz,pow_succ']; have mem := (valueRing z).mul_mem (value_X z) (ih (by omega))
    have digit : (if K-1-i∈b then (1:ℝ) else 0)∈valueRing z := by split_ifs; exact (valueRing z).one_mem; exact (valueRing z).zero_mem
    convert (valueRing z).sub_mem mem digit using 1 <;> ring

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

/-- Distinct chronological phases of a genuine closed packed path have
distinct residues, also after normalizing by the value of a designated site. -/
theorem chronological_separation (u len j q : ℕ) (lp : 0<len) (small : len≤2*W.n) (s : Fin 8 → Finset ℕ)
    (pulse : s 1=slide (range len) u) (slots : ∀ i,∀ z∈s i,z<W.rounds j) (qK : q≤8*W.rounds j) :
    let k := W.rounds j; let K := 8*k; let M := chronological (pack s) K W.gamma (W.start k s) q
    0<M ∧ ∀ i t : Fin K,i≠t → ∀ z∈valueRing W.gamma,W.gamma^i.val-W.gamma^t.val≠M⁻¹*z := by
  let k := W.rounds j; let K := 8*k; let z := W.gamma; let y := W.start k s; let b := pack s
  have kp : 0<k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
  have zp : 0<z := zero_lt_one.trans W.gamma_spec.1
  have den : 0<W.α^k-1 := sub_pos.mpr (one_lt_pow₀ W.gt_one kp.ne')
  have subset : b⊆range K := by
    intro i hi; obtain ⟨a,_,m⟩ := mem_biUnion.mp hi; obtain ⟨r,hr,e⟩ := mem_image.mp m; have l := slots a r hr; change 8*r+a.val=i at e; apply mem_range.mpr; dsimp only [K,k] at *; omega
  have cyc : (z^K-1)*y=packet b z := by
    change (W.gamma^(8*k)-1)*W.start k s=packet (pack s) W.gamma
    rw [pow_mul,W.gamma_spec.2.1,start,mul_comm (W.α^k-1),div_mul_cancel₀ _ den.ne']
  have mem : u∈s 1 := by rw [pulse]; exact mem_slide.mpr ⟨0,mem_range.mpr lp,by omega⟩
  have mark := (packed_bit s (1:Fin 8) u).mpr mem
  have yp : 0<y := div_pos (Finset.sum_pos' (fun i _=>pow_nonneg zp.le i) ⟨_,mark,pow_pos zp _⟩) den
  have Mpos : 0<chronological b K z y q := div_pos (add_pos_of_pos_of_nonneg yp (sum_nonneg (fun i _=>pow_nonneg zp.le i))) (pow_pos zp _)
  exact ⟨Mpos,W.packed_separation u len j q lp small s pulse Mpos.ne' (chronological_class b zp.ne' subset cyc q qK)⟩

end AlgebraicWord
end SynchronousBinary.Six.Word
