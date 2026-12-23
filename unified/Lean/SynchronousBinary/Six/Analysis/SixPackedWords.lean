import SynchronousBinary.Six.Clocks.SixClockWord

/-! Packing and unpacking the eight clock lanes. Evaluation at γ keeps the
individual word values at α separate. Whole-pulse nonvanishing supplies the
actual arithmetic hypothesis for phase recovery in the matrix limit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial
open scoped Polynomial Classical

def stripe (i : Fin 8) (s : Finset ℕ) := s.image fun j=>8*j+i.val
def pack (s : Fin 8 → Finset ℕ) := univ.biUnion fun i=>stripe i (s i)
def unpack (b : Finset ℕ) (i : Fin 8) := (b.filter (fun j=>j%8=i.val)).image (·/8)

lemma packed_bit (s : Fin 8 → Finset ℕ) (i : Fin 8) (j : ℕ) : 8*j+i.val∈pack s ↔ j∈s i := by
  constructor
  · intro h; obtain ⟨a,_,m⟩ := mem_biUnion.mp h; obtain ⟨k,hk,eq⟩ := mem_image.mp m
    have ai : a=i := Fin.ext (by change 8*k+a.val=8*j+i.val at eq; omega)
    subst a; have e : k=j := by change 8*k+i.val=8*j+i.val at eq; omega
    exact e ▸ hk
  · intro h; exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,h,rfl⟩⟩
lemma unpack_bit (s : Finset ℕ) (i : Fin 8) (j : ℕ) : j∈unpack s i ↔ 8*j+i.val∈s := by
  constructor
  · intro h; obtain ⟨k,hk,e⟩ := mem_image.mp h; obtain ⟨mem,md⟩ := mem_filter.mp hk
    change k/8=j at e; exact (show 8*j+i.val=k by omega) ▸ mem
  · intro h; exact mem_image.mpr ⟨8*j+i.val,mem_filter.mpr ⟨h,by omega⟩,by omega⟩
lemma pack_unpack (s : Finset ℕ) : pack (unpack s)=s := by
  ext j; let i : Fin 8 := ⟨j%8,Nat.mod_lt _ (by decide)⟩; have e : 8*(j/8)+i.val=j := by dsimp [i]; omega
  calc j∈pack (unpack s) ↔ j/8∈unpack s i := by have h := packed_bit (unpack s) i (j/8); rwa [e] at h
       _ ↔ _ := (unpack_bit s i (j/8)).trans (by rw [e])
lemma unpack_pack (s : Fin 8 → Finset ℕ) (i) : unpack (pack s) i=s i := by ext j; rw [unpack_bit,packed_bit]

/-- γ^a times the a-th lane, including its actual chronological offset. -/
lemma packed_value (s : Fin 8 → Finset ℕ) (γ : ℝ) : packet (pack s) γ=∑ i : Fin 8,γ^i.val*packet (s i) (γ^8) := by
  have dis : Set.Pairwise (↑(univ : Finset (Fin 8))) (Function.onFun Disjoint (fun i=>stripe i (s i))) := by
    intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro e he he'; obtain ⟨k,_,rfl⟩ := mem_image.mp he; obtain ⟨a,_,eq⟩ := mem_image.mp he'
    apply ne; apply Fin.ext; change 8*a+j.val=8*k+i.val at eq; omega
  rw [packet,pack,sum_biUnion dis]; apply sum_congr rfl; intro i _; rw [stripe,sum_image (fun a _ b _ eq=>by change 8*a+i.val=8*b+i.val at eq; omega),packet,mul_sum]
  exact sum_congr rfl (fun j _=>by rw [pow_add,pow_mul,mul_comm])

private def extendLane (a : Fin 8 → ℝ) (i : ℕ) := if h : i<8 then a ⟨i,h⟩ else 0
private lemma lanes_fin (a : Fin 8 → ℝ) (γ : ℝ) : lanes 8 γ (extendLane a)=∑ i : Fin 8,γ^i.val*a i := by rw [lanes,Finset.sum_range]; simp [extendLane]

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
lemma lane_values {s t : Fin 8 → Finset ℕ} : packet (pack s) W.gamma=packet (pack t) W.gamma ↔ ∀ i,packet (s i) W.α=packet (t i) W.α := by
  rw [packed_value,packed_value,W.gamma_spec.2.1]
  constructor
  · intro eq; let a (i : Fin 8) := packet (s i) W.α-packet (t i) W.α
    have m (b : Finset ℕ) : packet b W.α∈W.order := (binary_value b W.α) ▸ mem_value _ (binary b)
    have z := W.gamma_spec.2.2 (extendLane a) (fun i hi=>by rw [extendLane,dif_pos hi]; exact W.order.sub_mem (m _) (m _))
      (by rw [lanes_fin]; dsimp only [a]; simp only [mul_sub,sum_sub_distrib,eq,sub_self])
    exact fun i=>sub_eq_zero.mp (by simpa only [extendLane,dif_pos i.isLt] using z i.val i.isLt)
  · intro h; exact sum_congr rfl (fun i _=>congrArg (_*·) (h i))

/-- Packed words which close the same scalar recurrence have exactly the
specified lane values, without a commutation assumption between label PVMs. -/
lemma decode (s : Fin 8 → Finset ℕ) (b : Finset ℕ) : packet b W.gamma=packet (pack s) W.gamma ↔ ∀ i,packet (unpack b i) W.α=packet (s i) W.α := by
  nth_rw 1 [←pack_unpack b]; exact W.lane_values

def start (k : ℕ) (s : Fin 8 → Finset ℕ) := packet (pack s) W.gamma/(W.α^k-1)
lemma start_spec {k : ℕ} (pos : 0<k) (s : Fin 8 → Finset ℕ) : (W.α^k-1)*W.start k s=lanes 8 W.gamma (extendLane (fun i=>packet (s i) W.α)) := by
  rw [start,mul_comm (W.α^k-1),div_mul_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ W.gt_one pos.ne').ne'),lanes_fin,packed_value,W.gamma_spec.2.1]

theorem packed_separation (u length j q : ℕ) (len : 0<length) (short : length≤2*W.n) (s : Fin 8 → Finset ℕ) (pulse : s 1=slide (range length) u)
    {M : ℝ} (nz : M≠0) (origin : M-W.gamma^q*W.start (W.rounds j) s∈valueRing W.gamma) : ∀ i k : Fin (8*W.rounds j),i≠k → ∀ z∈valueRing W.gamma,W.gamma^i.val-W.gamma^k.val≠M⁻¹*z := by
  let a := extendLane (fun i=>packet (s i) W.α)
  have tag (i) (hi : i<8) : a i∈W.order := by rw [show a i=packet (s ⟨i,hi⟩) W.α from dif_pos hi,←binary_value]; exact mem_value ..
  have cyc := W.start_spec (mul_pos W.redOrder_pos (pow_pos (by decide) _) : 0<W.rounds j) s
  apply W.residue_separation j q nz tag cyc _ origin
  refine ⟨1,W.pulse_hit u length len short _ ?_⟩
  change a 1=W.α^u*packet (range length) W.α; rw [show a 1=packet (s 1) W.α from dif_pos (by decide),pulse,packet_slide]
end AlgebraicWord
end SynchronousBinary.Six.Word
