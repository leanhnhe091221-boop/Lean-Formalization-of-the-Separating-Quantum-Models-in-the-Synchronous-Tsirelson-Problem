import SynchronousBinary.Six.Clocks.SixWordMarkers

/-! The quotient test for a competing word. Clearing 4h negative positions
leaves an integral quotient of degree at most J+8h. The isolated markers force
its coefficients to be bits supported at the labels, and the two consecutive
central tests force their sum to equal one. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

private lemma convolution (p c : ℤ[X]) (k : ℕ) (h : ∀ j∈c.support,j≤k) : (p*c).coeff k=∑ j∈c.support,c.coeff j*p.coeff (k-j) := by
  conv_lhs => rw [c.as_sum_support_C_mul_X_pow,Finset.mul_sum,finsetSum_coeff]
  apply sum_congr rfl; intro j hj
  rw [show p*(C (c.coeff j)*X^j)=C (c.coeff j)*(p*X^j) by ring,coeff_C_mul,coeff_mul_X_pow',if_pos (h j hj)]

namespace Layout
variable {r S : Finset ℕ} {h J D : ℕ} (L : Layout r S h J D)
include L
private lemma spike {a : ℕ} (ha : a=160*h ∨ a=280*h) {c : ℤ[X]} (dc : c.natDegree≤J+8*h) {i : ℕ} (hi : i≤J+8*h) :
    (signedWord D r*c).coeff (a+i)= -c.coeff i := by
  have sz (j) (mem : j∈c.support) : j≤J+8*h := (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp mem)).trans dc
  have pos := L.pos; have room := L.room; have big := L.large
  rw [convolution _ c _ (fun j hj=>by have := sz j hj; rcases ha with e|e <;> omega)]
  have tag (j) (mem : j∈c.support) : a+i-j∈r ↔ j=i := by
    have bound := sz j mem
    rw [L.mask_spec _ (by rcases ha with e|e <;> omega)]
    rcases ha with e|e <;> omega
  calc _ = ∑ j∈c.support,(if j=i then -c.coeff i else 0) := by
         apply sum_congr rfl; intro j hj
         have bound := sz j hj; have lo : a+i-j≠0 := by rcases ha with e|e <;> omega
         have high : a+i-j≠D := by rcases ha with e|e <;> omega
         rw [signed_coeff,if_neg lo,if_neg high,zero_add]; by_cases e : j=i
         · rw [if_pos ((tag j hj).mpr e),if_pos e,e]; ring
         · rw [if_neg (fun m=>e ((tag j hj).mp m)),if_neg e]; ring
       _ = _ := by simp only [Finset.sum_ite_eq',Polynomial.mem_support_iff]; split_ifs with z
                   · rfl
                   · simp only [not_not.mp z,neg_zero]

/-- The algebraic classification step, with an explicit support width on the
cleared word supplied by the reciprocal-root bounds. -/
theorem quotient_single (b : Finset ℕ) (c : ℤ[X]) (dc : c.natDegree≤J+8*h)
    (eq : binary b=X^(4*h)*marker r S h J+signedWord D r*c) :
    ∃ s∈S,c=X^(4*h+s) ∧ b=slide (allowed r S h J D s) (4*h) := by
  have pos := L.pos; have room := L.room; have big := L.large
  have zbit (k) : 0≤(binary b).coeff k ∧ (binary b).coeff k≤1 := by rw [binary_coeff]; split_ifs <;> norm_num
  have read (k : ℕ) : (binary b).coeff (k+4*h)=(if k∈cover r S h J then 1 else 0)+(if k=40*h+J+1 then 1 else 0)+(signedWord D r*c).coeff (k+4*h) := by rw [eq,coeff_add,coeff_X_pow_mul,marker,coeff_add,binary_coeff,coeff_X_pow]
  have probe (a : ℕ) (ha : a=160*h ∨ a=280*h) (i : ℕ) (hi : i≤J+8*h) :
      (binary b).coeff (a+i)=(if a+i-4*h∈cover r S h J then 1 else 0)-c.coeff i := by
    have e := read (a+i-4*h); have get : a+i-4*h+4*h=a+i := by rcases ha with v|v <;> omega
    rw [get,if_neg (by rcases ha with v|v <;> omega : a+i-4*h≠40*h+J+1),add_zero,L.spike ha dc hi] at e; exact e
  have bit (i) : c.coeff i=0 ∨ c.coeff i=1 := by
    by_cases hi : i≤J+8*h
    · have e := probe _ (Or.inr rfl) i hi; rw [if_pos (L.probe_seven hi)] at e; have h := zbit (280*h+i)
      omega
    · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))
  have support (i : ℕ) (mem : i∈c.support) : i∈slide S (4*h) := by
    have nz := Polynomial.mem_support_iff.mp mem; have one := (bit i).resolve_left nz
    have hi := (le_natDegree_of_ne_zero nz).trans dc
    by_contra out; have e := probe _ (Or.inl rfl) i hi; rw [if_neg (fun z=>out ((L.probe_four hi).mp z)),one] at e
    have hn := (zbit (160*h+i)).1; omega
  have center (j : ℕ) (e : ℕ) (mj : j∈c.support) (he : e≤1) : (signedWord D r).coeff ((40*h+J+e+4*h)-j)= -1 := by
    obtain ⟨s,hs,eq⟩ := mem_slide.mp (support j mj); have l := L.labels s hs
    have inside : (40*h+J+e+4*h-j)∈r := (L.mask_spec _ (by omega)).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    rw [signed_coeff,if_pos inside,if_neg (by omega),if_neg (by omega)]; norm_num
  have val (e : ℕ) (he : e≤1) : (signedWord D r*c).coeff (40*h+J+e+4*h)= -(c.support.card:ℤ) := by
    rw [convolution _ c _ (fun j hj=>by have := (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans dc; omega)]
    have eq : (∑ j∈c.support,c.coeff j*(signedWord D r).coeff (40*h+J+e+4*h-j))=∑ _j∈c.support,(-1:ℤ) := sum_congr rfl (fun j hj=>by rw [center j e hj he,(bit j).resolve_left (Polynomial.mem_support_iff.mp hj),one_mul])
    rw [eq]; simp
  have mass (e : ℕ) (he : e≤1) := read (40*h+J+e)
  have l := mass 0 (by omega); have u := mass 1 (by omega); have l₀ := zbit (40*h+J+0+4*h); have u₁ := zbit (40*h+J+1+4*h)
  rw [if_pos (L.cover_broad 0 (by omega)),if_neg (by omega),val 0 (by omega)] at l
  rw [if_pos (L.cover_broad 1 (by omega)),if_pos rfl,val 1 (by omega)] at u
  have size : c.support.card=1 := by omega
  obtain ⟨j,sj⟩ := Finset.card_eq_one.mp size
  have jm : j∈c.support := sj ▸ mem_singleton_self j
  obtain ⟨s,hs,ej⟩ := mem_slide.mp (support j jm)
  have cc : c=X^j := by
    ext k; rw [coeff_X_pow]; by_cases e : k=j
    · rw [if_pos e,e]; exact (bit j).resolve_left (Polynomial.mem_support_iff.mp jm)
    · rw [if_neg e]; exact notMem_support_iff.mp (fun z=>e (mem_singleton.mp (sj ▸ z)))
  refine ⟨s,hs,cc.trans (congrArg _ ej.symm),?_⟩
  have out : binary b=binary (slide (allowed r S h J D s) (4*h)) := by rw [binary_slide,L.actual_word hs,eq,cc,←ej,pow_add]; ring
  ext k; have two := congrArg (fun p : ℤ[X]=>p.coeff k) out; simp only [binary_coeff] at two; split_ifs at two <;> simp_all
end Layout
end SynchronousBinary.Six.Word
