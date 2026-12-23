import SynchronousBinary.Six.Analysis.SixAlgebraicWord

/-! The manuscript's marker geometry, at the cofinal integral scale b=40h.
The sets need not be intervals: S is the actual finite label set. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

def slide (S : Finset ℕ) (j : ℕ) := S.image (j+·)
lemma mem_slide {S : Finset ℕ} {j i : ℕ} : i∈slide S j ↔ ∃ a∈S,j+a=i := mem_image
lemma binary_slide (S : Finset ℕ) (j : ℕ) : binary (slide S j)=X^j*binary S := by
  unfold binary slide; rw [sum_image (fun _ _ _ _ e=>Nat.add_left_cancel e),Finset.mul_sum]; exact sum_congr rfl (fun i _=>pow_add ..)
lemma packet_slide (S : Finset ℕ) (j : ℕ) (x : ℝ) : packet (slide S j) x=x^j*packet S x := by
  unfold packet slide; rw [sum_image (fun _ _ _ _ e=>Nat.add_left_cancel e),Finset.mul_sum]; exact sum_congr rfl (fun i _=>pow_add ..)

def cover (r S : Finset ℕ) (h J : ℕ) := (S.biUnion (slide r)) ∪ Icc (276*h) (280*h+J+4*h)
def marker (r S : Finset ℕ) (h J : ℕ) : ℤ[X] := binary (cover r S h J)+X^(40*h+J+1)
def allowed (r S : Finset ℕ) (h J D j : ℕ) := ((cover r S h J \ slide r j) ∪ {40*h+J+1,j,D+j})

/-- Only the finite combinatorial conditions on the two ends; no hidden
hypothesis about binary representations or coefficients of a quotient. -/
structure Layout (r S : Finset ℕ) (h J D : ℕ) : Prop where
  large : 800*h<D
  pos : 0<h
  room : J<h
  labels : ∀ s∈S,s≤J
  nonempty : S.Nonempty
  interior : ∀ k : ℕ, k ∈ r → 0 < k ∧ k < D
  symm : ∀ k≤D,k∈r ↔ D-k∈r
  tag : ∀ k≤320*h,k∈r ↔ mask (40*h) k

namespace Layout
variable {r S : Finset ℕ} {h J D : ℕ} (L : Layout r S h J D)
include L
lemma mask_spec (k : ℕ) (hk : k≤320*h) : k∈r ↔ (20*h≤k ∧ k≤30*h ∧ Even k) ∨ (40*h≤k ∧ k≤80*h) ∨ k=160*h ∨ k=280*h := by
  rw [L.tag k hk]; simp only [mask,show 40*h/2=20*h by omega,show 3*(40*h)/4=30*h by omega,show 2*(40*h)=80*h by omega,show 4*(40*h)=160*h by omega,show 7*(40*h)=280*h by omega]
lemma bounds {k : ℕ} (mem : k∈r) : 20*h≤k ∧ k≤D-20*h := by
  have lo (i) (hi : i∈r) : 20*h ≤ i := by by_contra! lt; have t := (L.mask_spec i (by omega)).mp hi; rcases t with t|t|t|t <;> omega
  have d := (L.interior k mem).2; have u := lo _ ((L.symm k d.le).mp mem); exact ⟨lo k mem,by omega⟩
lemma broad {s : ℕ} (hs : s∈S) (e : ℕ) (he : e≤1) : 40*h+J+e∈slide r s := by
  have le := L.labels s hs; have room := L.room; have p := L.pos
  refine mem_slide.mpr ⟨40*h+J+e-s,?_,by omega⟩
  exact (L.mask_spec _ (by omega)).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩))
lemma cover_broad (e : ℕ) (he : e≤1) : 40*h+J+e∈cover r S h J := by
  obtain ⟨s,hs⟩ := L.nonempty; exact mem_union_left _ (mem_biUnion.mpr ⟨s,hs,L.broad hs e he⟩)
lemma cover_bounds {k : ℕ} (mem : k∈cover r S h J) : J<k ∧ k<D := by
  have room := L.room; have big := L.large; rcases mem_union.mp mem with q|q
  · obtain ⟨s,hs,slot⟩ := mem_biUnion.mp q; obtain ⟨i,hi,e⟩ := mem_slide.mp slot
    have bd := L.bounds hi; have le := L.labels s hs; omega
  · obtain ⟨l,u⟩ := mem_Icc.mp q; omega
lemma stay {s k : ℕ} (hs : s∈S) (hk : k∈slide r s) : k∈cover r S h J := mem_union_left _ (mem_biUnion.mpr ⟨s,hs,hk⟩)

omit L in
private lemma markers_bit (base sub spike low high : Prop) [Decidable base] [Decidable sub] [Decidable spike] [Decidable low] [Decidable high] (contained : sub → base) (extra : spike → sub)
    (dis₀ : base → ¬low) (dis₁ : base → ¬high) (ends : low → ¬high) :
    (if (base ∧ ¬sub) ∨ spike ∨ low ∨ high then (1:ℤ) else 0)=
      (if base then 1 else 0)+(if spike then 1 else 0)+(((if low then 1 else 0)+(if high then 1 else 0))-(if sub then 1 else 0)) := by
  by_cases base <;> by_cases sub <;> by_cases spike <;> by_cases low <;> by_cases high <;> simp_all

/-- Every intended translate is binary, with the unique end markings at s. -/
theorem actual_word {s : ℕ} (hs : s∈S) : binary (allowed r S h J D s)=marker r S h J+X^s*signedWord D r := by
  ext k
  have hi := L.broad hs 1 le_rfl; have high := L.large; have room := L.room; have ls := L.labels s hs; have p := L.pos
  have base : X^s*signedWord D r=X^s+X^(D+s)-binary (slide r s) := by rw [signedWord,mul_sub,mul_add,mul_one,binary_slide,←pow_add,Nat.add_comm s D]
  rw [base,marker,coeff_add,coeff_add,coeff_sub,coeff_add,binary_coeff,binary_coeff,binary_coeff,coeff_X_pow,coeff_X_pow,coeff_X_pow]
  simp only [allowed,mem_union,mem_sdiff,mem_insert,mem_singleton]
  have ac : k∈slide r s → k∈cover r S h J := L.stay hs
  have cc : k∈cover r S h J → J<k ∧ k<D := L.cover_bounds
  have bc : k=40*h+J+1 → k∈slide r s := fun e=>e.symm ▸ hi
  exact markers_bit (k∈cover r S h J) (k∈slide r s) (k=40*h+J+1) (k=s) (k=D+s) ac bc
    (fun x=>by have bd := cc x; omega) (fun x=>by have bd := cc x; omega) (fun _=>by omega)

/-- At the high isolated monitor the cover is filled, whereas at the low
monitor the cover is exactly the label indicator (after clearing X^(4h)). -/
lemma probe_seven {i : ℕ} (hi : i≤J+8*h) : 280*h+i-4*h∈cover r S h J := by
  apply mem_union_right; apply mem_Icc.mpr; omega
lemma probe_four {i : ℕ} (hi : i≤J+8*h) : (160*h+i-4*h∈cover r S h J) ↔ i∈slide S (4*h) := by
  have hp := L.pos; have room := L.room
  constructor
  · intro m; rcases mem_union.mp m with v|v
    · obtain ⟨s,hs,q⟩ := mem_biUnion.mp v; obtain ⟨k,hk,e⟩ := mem_slide.mp q; have le := L.labels s hs
      have mk := (L.mask_spec k (by omega)).mp hk; have eq : k=160*h := by rcases mk with v|v|v|v <;> omega
      exact mem_slide.mpr ⟨s,hs,by omega⟩
    · have := mem_Icc.mp v; omega
  · intro m; obtain ⟨s,hs,e⟩ := mem_slide.mp m
    exact mem_union_left _ (mem_biUnion.mpr ⟨s,hs,mem_slide.mpr ⟨160*h,(L.mask_spec _ (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))),by omega⟩⟩)

lemma end_slots {s : ℕ} (hs : s∈S) (k : ℕ) (hk : k≤J) :
    (k∈allowed r S h J D s ↔ k=s) ∧ (D+k∈allowed r S h J D s ↔ k=s) := by
  have high := L.large; have room := L.room; have p := L.pos; have le := L.labels s hs
  have nc : k∉cover r S h J := fun c=>by have := L.cover_bounds c; omega
  have nc' : D+k∉cover r S h J := fun c=>by have := L.cover_bounds c; omega
  simp only [allowed,mem_union,mem_sdiff,nc,nc',false_and,false_or,mem_insert,mem_singleton]; omega

lemma reflected_slot {s t : ℕ} (hs : s∈S) (ht : t∈S) : (D-160*h+t∈allowed r S h J D s) ↔ s≠t := by
  have p := L.pos; have big := L.large; have room := L.room; have bs := L.labels s hs; have bt := L.labels t ht
  have iso {j : ℕ} (hj : j∈S) : (D-160*h+t∈slide r j) ↔ j=t := by
    have jle := L.labels j hj
    constructor
    · intro m; obtain ⟨a,ha,e⟩ := mem_slide.mp m; have al := (L.interior a ha).2.le
      have mm := (L.mask_spec (D-a) (by omega)).mp ((L.symm a al).mp ha); rcases mm with m|m|m|m <;> omega
    · rintro rfl; apply mem_slide.mpr; refine ⟨D-160*h,?_,by omega⟩
      apply (L.symm _ (by omega)).mpr; rw [show D-(D-160*h)=160*h by omega]; exact (L.mask_spec _ (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have cin := L.stay ht ((iso ht).mpr rfl)
  simp only [allowed,mem_union,mem_sdiff,cin,true_and,iso hs,mem_insert,mem_singleton]; omega
end Layout
end SynchronousBinary.Six.Word
