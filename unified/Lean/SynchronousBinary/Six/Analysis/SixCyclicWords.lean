import SynchronousBinary.Six.Analysis.SixSafeCut

/-! Exact rotation of the integer exponents at the clock root. Low bits gain
K−a; high bits wrap by subtracting a. At a safe cut ordinary translations
suffice on every sparse lane, including the holes of the full mask lane. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset
open scoped Classical

def turn (K a j : ℕ) := if j<a then K-a+j else j-a
def spin (K a : ℕ) (b : Finset ℕ) := b.image (turn K a)
lemma turn_lt {j K a : ℕ} (jk : j<K) (ak : a≤K) : turn K a j<K := by unfold turn; split_ifs <;> omega
lemma turn_inv {j K a : ℕ} (jk : j<K) (ak : a≤K) : turn K (K-a) (turn K a j)=j := by unfold turn; split_ifs <;> omega
lemma turn_inj {i j K a : ℕ} (ik : i<K) (jk : j<K) (ak : a≤K) (e : turn K a i=turn K a j) : i=j := by simpa only [turn_inv ik ak,turn_inv jk ak] using congrArg (turn K (K-a)) e
lemma spin_sub {K a : ℕ} {s : Finset ℕ} (sub : s⊆range K) (ak : a≤K) : spin K a s⊆range K := by intro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact mem_range.mpr (turn_lt (mem_range.mp (sub hi)) ak)
lemma turn_mem {K a i : ℕ} {s : Finset ℕ} (sub : s⊆range K) (ak : a≤K) (ik : i<K) : turn K a i∈spin K a s ↔ i∈s := by
  constructor
  · rintro m; obtain ⟨j,hj,eq⟩ := mem_image.mp m; exact turn_inj (mem_range.mp (sub hj)) ik ak eq ▸ hj
  · intro m; exact mem_image.mpr ⟨i,m,rfl⟩

/-- Rotation changes the evaluation by an explicit boundary term. -/
lemma rotated_packet {K a : ℕ} (ak : a≤K) {s : Finset ℕ} (sub : s⊆range K) (z : ℝ) :
    z^a*packet (spin K a s) z=packet s z+(z^K-1)*prefixValue s z a := by
  unfold packet spin; rw [sum_image (fun i hi j hj e=>turn_inj (mem_range.mp (sub hi)) (mem_range.mp (sub hj)) ak e),Finset.mul_sum]
  have pre : prefixValue s z a=∑ i∈s,if i<a then z^i else 0 := by rw [prefixValue,packet,show s∩range a=s.filter (·<a) by ext; simp,Finset.sum_filter]
  rw [pre,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i hi; by_cases l : i<a
  · rw [turn,if_pos l,if_pos l,←pow_add,show a+(K-a+i)=K+i by omega,pow_add]; ring
  · rw [turn,if_neg l,if_neg l,mul_zero,add_zero,←pow_add,show a+(i-a)=i by omega]
lemma rotated_root_value {K a : ℕ} (ak : a≤K) {s : Finset ℕ} (sub : s⊆range K) {z y : ℝ} (nz : z≠0) (close : (z^K-1)*y=packet s z) :
    packet (spin K a s) z=(z^K-1)*backwards s z y a := by
  apply mul_left_cancel₀ (pow_ne_zero a nz); rw [rotated_packet ak sub,backwards,←close]; field_simp

/-- The output lane and round offset of a pre-cut bit, in Euclidean division
by eight. `laneTurn` is injective even at a non-round-aligned root. -/
def laneTurn (d : ℕ) (i : Fin 8) : Fin 8 := ⟨(i.val+d)%8,Nat.mod_lt _ (by decide)⟩
def carry (d : ℕ) (i : Fin 8) := (i.val+d)/8
lemma laneTurn_inj (d) : Function.Injective (laneTurn d) := by intro i j e; apply Fin.ext; have h := congrArg Fin.val e; change (i.val+d)%8=(j.val+d)%8 at h; omega
lemma turn_lane {a k t : ℕ} (ak : a≤8*k) (_ti : t<k) (i : Fin 8) :
    turn (8*k) a (8*t+i.val)%8=(laneTurn (8*k-a) i).val := by
  unfold turn laneTurn; dsimp only; split_ifs <;> omega
lemma early_index {a k t : ℕ} (_ak : a≤8*k) (i : Fin 8) (early : 8*t+i.val<a) :
    turn (8*k) a (8*t+i.val)=8*(carry (8*k-a) i+t)+(laneTurn (8*k-a) i).val := by rw [turn,if_pos early]; dsimp [carry,laneTurn]; omega

lemma early_lane {a k : ℕ} (ak : a≤8*k) (s : Fin 8 → Finset ℕ) (sub : ∀ i,s i⊆range k) (i : Fin 8) (early : ∀ t∈s i,8*t+i.val<a) :
    unpack (spin (8*k) a (pack s)) (laneTurn (8*k-a) i)=slide (s i) (carry (8*k-a) i) := by
  ext j; rw [unpack_bit,mem_slide]; constructor
  · intro h; obtain ⟨e,he,eq⟩ := mem_image.mp h; obtain ⟨p,_,hp⟩ := mem_biUnion.mp he; obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    have te := turn_lane ak (mem_range.mp (sub p ht)) p
    rw [eq] at te
    have pi : p=i := laneTurn_inj (8*k-a) (Fin.ext (by omega))
    subst p; rw [early_index ak i (early t ht)] at eq
    exact ⟨t,ht,by omega⟩
  · rintro ⟨t,ht,rfl⟩; have h := early_index ak i (early t ht)
    exact mem_image.mpr ⟨_,(packed_bit s i t).mpr ht,h⟩

/-- Complementation is within one full lane of the fixed period, not within
a support interval. A cut after the last hole turns the holes into an
ordinary translation. -/
lemma holes_lane {a k : ℕ} (ak : a≤8*k) (s : Fin 8 → Finset ℕ) (sub : ∀ i,s i⊆range k) (i : Fin 8) (holes : Finset ℕ)
    (mask : s i=range k\holes) (hin : holes⊆range k) (early : ∀ t∈holes,8*t+i.val<a) :
    range k\unpack (spin (8*k) a (pack s)) (laneTurn (8*k-a) i)=slide holes (carry (8*k-a) i) := by
  ext j; rw [mem_sdiff,mem_range,unpack_bit,mem_slide]
  let p := laneTurn (8*k-a) i
  let E := 8*j+p.val
  have all : pack s⊆range (8*k) := by intro e mem; obtain ⟨v,_,h⟩ := mem_biUnion.mp mem; obtain ⟨t,ht,rfl⟩ := mem_image.mp h; have l := mem_range.mp (sub v ht); rw [mem_range]; omega
  constructor
  · rintro ⟨jk,no⟩
    let old := turn (8*k) (8*k-a) E
    have ek : E<8*k := by dsimp only [E]; omega
    have ok : old<8*k := turn_lt ek (Nat.sub_le ..)
    have fwd : turn (8*k) a old=E := by have h := turn_inv ek (Nat.sub_le (8*k) a); rwa [Nat.sub_sub_self ak] at h
    let v : Fin 8 := ⟨old%8,Nat.mod_lt _ (by decide)⟩; let t := old/8; have id : 8*t+v.val=old := by dsimp only [t,v]; omega
    have te := turn_lane ak (t := t) (by dsimp only [t]; omega) v; rw [id,fwd] at te
    have vi : v=i := laneTurn_inj (8*k-a) (Fin.ext (by dsimp only [E,p] at te; omega))
    have orig : 8*t+i.val=old := vi ▸ id
    have z : t∉s i := by intro h; apply no; exact mem_image.mpr ⟨_,(packed_bit s i t).mpr h,by rw [orig,fwd]⟩
    rw [mask,mem_sdiff,mem_range] at z; have thi : t<k := by dsimp only [t]; omega
    have hh : t∈holes := by by_contra nh; exact z ⟨thi,nh⟩
    have eq := early_index ak i (early t hh)
    rw [orig,fwd] at eq; refine ⟨t,hh,?_⟩; change 8*j+p.val=_ at eq; change carry (8*k-a) i+t=j; dsimp only [p] at eq; omega
  · rintro ⟨t,ht,rfl⟩; have tk := mem_range.mp (hin ht); have old : 8*t+i.val<8*k := by omega
    have e := early_index ak i (early t ht); have small := turn_lt old ak
    rw [e] at small; refine ⟨by omega,?_⟩; rw [←e,turn_mem all ak old,packed_bit,mask,mem_sdiff]; exact fun z=>z.2 ht

end SynchronousBinary.Six.Word
