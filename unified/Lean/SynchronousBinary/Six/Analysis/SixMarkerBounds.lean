import SynchronousBinary.Six.Clocks.SixWordMarkers

/-! Uniform endpoint evaluations of the cover word. These estimates are
independent of the chosen polynomial degree and control both tails of a
binary Laurent competitor. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial
open scoped Polynomial Classical

lemma binary_value (s : Finset ℕ) (x : ℝ) : realValue (binary s) x=packet s x := by simp [binary,realValue,eval₂_finsetSum,packet]
private lemma packet_union (s t : Finset ℕ) {x : ℝ} (hx : 0≤x) : packet (s∪t) x≤packet s x+packet t x := by
  have e := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun i=>x^i)
  change (∑ i∈s∪t,x^i)≤_; unfold packet; linarith only [e,Finset.sum_nonneg (s := s∩t) (fun i _=>pow_nonneg hx i)]
private lemma union_bound (S : Finset ℕ) (f : ℕ → Finset ℕ) {x u : ℝ} (hx : 0≤x) (bound : ∀ s∈S,packet (f s) x≤u) : packet (S.biUnion f) x≤(S.card:ℝ)*u := by
  induction S using Finset.induction_on with
  | empty => simp [packet]
  | insert i s ne ih => rw [Finset.biUnion_insert,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]; have b := packet_union (f i) (s.biUnion f) hx
                        linarith only [b,bound i (mem_insert_self ..),ih (fun j hj=>bound j (mem_insert_of_mem hj))]

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N) {S : Finset ℕ} {J : ℕ}
lemma layout (hm : 2≤m) (non : S.Nonempty) (le : ∀ j∈S,j≤J) (room : J<m^120) : Layout W.s S (m^120) J (2*W.n) := by
  let h := m^120; let D := 2*W.n
  have pos : 0<h := by dsimp [h]; positivity
  have high := W.degree_large
  refine ⟨by dsimp [D,h] at *; omega,pos,room,le,non,W.interior,W.symmetric,?_⟩
  intro k hk; by_cases z : k=0
  · subst k; have ns : 0∉W.s := fun v=>(W.interior 0 v).1.false
    simp only [ns,false_iff,mask]; omega
  · exact W.ends k (Nat.pos_of_ne_zero z) (by omega)

lemma marker_bounds (hm : 2≤m) (L : Layout W.s S (m^120) J (2*W.n)) :
    realValue (marker W.s S (m^120) J) W.α⁻¹ ≤ 2*(S.card:ℝ)+2 ∧
    realValue (marker W.s S (m^120) J) W.α ≤ W.α^(2*W.n+J)*(2*(S.card:ℝ)+2) := by
  let h := m^120; let D := 2*W.n; let x := W.α; let y := x⁻¹; let v := Icc (276*h) (280*h+J+4*h)
  have p : 0<x := zero_lt_one.trans W.gt_one; have x1 : 1≤x := W.gt_one.le
  have yp : 0≤y := inv_nonneg.mpr p.le; have y1 : y≤1 := inv_le_one_of_one_le₀ x1
  have hi : 800*h<D := L.large; have room : J<h := L.room; have h0 : 0<h := L.pos
  have r0 : packet W.s y=1+y^D := by have z := W.inv_root; change W.f.eval₂ (Int.castRingHom ℝ) y=0 at z; rw [eval₂_eq_eval_map,signed_eval] at z; linarith only [z]
  have r1 : packet W.s x=1+x^D := by have z := W.positive_root; change W.f.eval₂ (Int.castRingHom ℝ) x=0 at z; rw [eval₂_eq_eval_map,signed_eval] at z; linarith only [z]
  have sl (s : ℕ) (mem : s∈S) : packet (slide W.s s) y≤2 := by rw [packet_slide,r0]; exact (mul_le_mul (pow_le_one₀ yp y1) (by linarith only [pow_le_one₀ yp y1 (n := D)] : 1+y^D≤2) (by positivity) zero_le_one).trans_eq (one_mul _)
  have sr (s : ℕ) (mem : s∈S) : packet (slide W.s s) x≤2*x^(D+J) := by
    rw [packet_slide,r1,pow_add]; have b : 1+x^D≤2*x^D := by linarith only [one_le_pow₀ x1 (n := D)]
    exact (mul_le_mul (pow_le_pow_right₀ x1 (L.labels s mem)) b (by positivity) (pow_nonneg p.le _)).trans_eq (by ring)
  have card : v.card≤10*h := by dsimp only [v]; rw [Nat.card_Icc]; omega
  have m2 : (2:ℝ)≤m := by exact_mod_cast hm
  have small : (v.card:ℝ)≤x^(64*h) := by
    have mm : (10:ℝ)≤(m:ℝ)^8 := by calc (10:ℝ) ≤ 2^8 := by norm_num
                                           _ ≤ _ := pow_le_pow_left₀ (by norm_num) m2 _
    have scale : (m:ℝ)^2 ≤ x^h := W.scale_lower.le
    calc _ ≤ (10:ℝ)*m^120 := by exact_mod_cast card
         _ ≤ (m:ℝ)^8*m^120 := mul_le_mul_of_nonneg_right mm (by positivity)
         _ = ((m:ℝ)^2)^64 := by ring
         _ ≤ (x^h)^64 := pow_le_pow_left₀ (by positivity) scale _
         _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have lwin : packet v y≤1 := by
    calc packet v y ≤ ∑ _i∈v,y^(64*h) := sum_le_sum (fun i hi=>pow_le_pow_of_le_one yp y1 (by have mem := mem_Icc.mp hi; omega))
         _ = (v.card:ℝ)*(x^(64*h))⁻¹ := by rw [sum_const,nsmul_eq_mul,show y=x⁻¹ from rfl,inv_pow]
         _ ≤ 1 := by rwa [←div_eq_mul_inv,div_le_one (pow_pos p _)]
  have rwin : packet v x≤x^(D+J) := by
    let k := D+J-64*h
    calc packet v x ≤ ∑ _i∈v,x^k := sum_le_sum (fun i mem=>pow_le_pow_right₀ x1 (by have q := mem_Icc.mp mem; dsimp [k]; omega))
         _ = (v.card:ℝ)*x^k := by simp
         _ ≤ x^(64*h)*x^k := mul_le_mul_of_nonneg_right small (pow_nonneg p.le _)
         _ = _ := by rw [←pow_add,show 64*h+k=D+J by dsimp [k]; omega]
  have val (z : ℝ) : realValue (marker W.s S h J) z=packet (cover W.s S h J) z+z^(40*h+J+1) := by rw [marker,realValue,eval₂_add,eval₂_X_pow]; exact congrArg (·+_) (binary_value _ _)
  constructor
  · rw [val]; change packet ((S.biUnion (slide W.s))∪v) y+y^(40*h+J+1)≤2*(S.card:ℝ)+2; linarith only [packet_union (S.biUnion (slide W.s)) v yp,union_bound S (slide W.s) yp sl,lwin,pow_le_one₀ yp y1 (n := 40*h+J+1)]
  · rw [val]; change packet ((S.biUnion (slide W.s))∪v) x+x^(40*h+J+1)≤x^(D+J)*(2*(S.card:ℝ)+2); linarith only [packet_union (S.biUnion (slide W.s)) v p.le,union_bound S (slide W.s) p.le sr,rwin,pow_le_pow_right₀ x1 (by omega : 40*h+J+1≤D+J)]
end AlgebraicWord
end SynchronousBinary.Six.Word
