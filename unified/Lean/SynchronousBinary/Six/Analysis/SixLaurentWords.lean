import SynchronousBinary.Six.Clocks.SixWordQuotient
import SynchronousBinary.Six.Analysis.SixMarkerBounds

/-! Classification of binary Laurent words, with no restriction on their
initial exponent. Positive coefficients and evaluation at both reciprocal
conjugates bound the support before applying the quotient test. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial Set
open scoped Polynomial Classical

def laurent (s : Finset ℤ) (x : ℝ) := ∑ j∈s,x^j
def integral (s : Finset ℕ) := s.image Int.ofNat
def clearWord (s : Finset ℤ) (a : ℕ) := s.image (fun j : ℤ=>(j+(a:ℤ)).toNat)

lemma laurent_integral (s : Finset ℕ) (x : ℝ) : laurent (integral s) x=packet s x := by simp [laurent,integral,packet]
lemma clear_value (s : Finset ℤ) (a : ℕ) (h : ∀ j∈s,0≤j+a) {x : ℝ} (nz : x≠0) :
    packet (clearWord s a) x=x^a*laurent s x := by
  unfold packet clearWord laurent
  rw [sum_image (fun i hi j hj e=>by change (i+a).toNat=(j+a).toNat at e; have h1 := h i hi; have h2 := h j hj; omega),Finset.mul_sum]
  apply sum_congr rfl; intro j hj
  rw [←zpow_natCast,Int.toNat_of_nonneg (h j hj),zpow_add₀ nz,zpow_natCast,mul_comm]
lemma clear_eq {s t : Finset ℤ} (a : ℕ) (hs : ∀ j∈s,0≤j+a) (ht : ∀ j∈t,0≤j+a) (e : clearWord s a=clearWord t a) : s=t := by
  have undo (w : Finset ℤ) (hp : ∀ j∈w,0≤j+a) : (clearWord w a).image (fun n : ℕ=>(n:ℤ)-a)=w := by
    ext j; constructor
    · intro mem; obtain ⟨i,hi,rfl⟩ := mem_image.mp mem; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; simpa only [Int.toNat_of_nonneg (hp j hj),add_sub_cancel_right] using hj
    · intro hj; exact mem_image.mpr ⟨(j+a).toNat,mem_image.mpr ⟨j,hj,rfl⟩,by rw [Int.toNat_of_nonneg (hp j hj),add_sub_cancel_right]⟩
  exact (undo s hs).symm.trans ((congrArg (fun w : Finset ℕ=>w.image (fun n : ℕ=>(n:ℤ)-a)) e).trans (undo t ht))
lemma clear_integral (s : Finset ℕ) (a : ℕ) : clearWord (integral s) a=slide s a := by
  rw [clearWord,integral,Finset.image_image]; apply Finset.image_congr; intro j _; change ((j:ℤ)+a).toNat=a+j; omega

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
/-- Clearing arbitrary negative powers transfers a word equality to the other
real embedding. Both words are evaluated at the *same* conjugate. -/
lemma reflected_value (s : Finset ℤ) (p : ℤ[X]) (e : laurent s W.α=realValue p W.α) : laurent s W.α⁻¹=realValue p W.α⁻¹ := by
  let a := s.sup Int.natAbs
  have low (j : ℤ) (hj : j∈s) : 0≤j+a := by have bound : j.natAbs≤a := le_sup hj; omega
  have pos := zero_lt_one.trans W.gt_one
  let g : ℤ[X] := binary (clearWord s a)-X^a*p
  have idv (x : ℝ) (nz : x≠0) : realValue g x=x^a*(laurent s x-realValue p x) := by
    change (binary _-X^a*p).eval₂ _ x=_; rw [eval₂_sub,eval₂_mul,eval₂_X_pow,←realValue,binary_value,clear_value s a low nz,mul_sub]; rfl
  have z : realValue g W.α=0 := by rw [idv _ pos.ne',e,sub_self,mul_zero]
  have z' := (W.conjugate_value g).mp z; rw [idv _ (inv_ne_zero pos.ne'),mul_eq_zero] at z'
  exact sub_eq_zero.mp (z'.resolve_left (pow_ne_zero _ (inv_ne_zero pos.ne')))

lemma confinement (s : Finset ℤ) (p : ℤ[X]) {l u : ℤ} (lo : realValue p W.α⁻¹≤W.α^(-l)) (hi : realValue p W.α≤W.α^u)
    (eq : laurent s W.α=realValue p W.α) : ∀ k∈s,l≤k ∧ k≤u := by
  intro k mem; have pos := zero_lt_one.trans W.gt_one
  have mono (x : ℝ) (p : 0<x) : x^k≤laurent s x := single_le_sum (fun j _=>zpow_nonneg p.le j) mem
  have upper := (mono W.α pos).trans (eq ▸ hi)
  have lower := (mono W.α⁻¹ (inv_pos.mpr pos)).trans (W.reflected_value s _ eq ▸ lo)
  rw [inv_zpow'] at lower
  exact ⟨neg_le_neg_iff.mp ((zpow_le_zpow_iff_right₀ W.gt_one).mp lower),(zpow_le_zpow_iff_right₀ W.gt_one).mp upper⟩

/-- Every binary Laurent representation of the marked value is one of the
selected translations. No irreducibility or coefficient-prescription oracle
is passed in: both follow from `exists_algebraic_word`. -/
theorem classify (hm : 2≤m) {S : Finset ℕ} {J : ℕ} (L : Layout W.s S (m^120) J (2*W.n)) (size : 2*S.card+2≤m) (b : Finset ℤ) :
    laurent b W.α=realValue (marker W.s S (m^120) J) W.α ↔
      ∃ s∈S,b=integral (allowed W.s S (m^120) J (2*W.n) s) := by
  let h := m^120; let D := 2*W.n; let a := 4*h; let M := marker W.s S h J; let x := W.α
  have p : 0<x := zero_lt_one.trans W.gt_one; have x1 : 1≤x := W.gt_one.le
  have h0 : 0<h := L.pos; have large : 800*h<D := L.large; have room := L.room
  constructor
  · intro eq
    have sR : 2*(S.card:ℝ)+2≤(m:ℝ) := by exact_mod_cast size
    have mR : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
    have scale : 2*(S.card:ℝ)+2≤x^a := by
      calc _ ≤ (m:ℝ)^2 := sR.trans (by simpa only [pow_one] using pow_le_pow_right₀ mR (by decide : 1≤2))
           _ ≤ x^h := W.scale_lower.le
           _ ≤ _ := pow_le_pow_right₀ x1 (by dsimp only [a]; omega)
    obtain ⟨lb,ub⟩ := W.marker_bounds hm L
    have lu := W.confinement b M (l := -(a:ℤ)) (u := ((D+J+a:ℕ):ℤ)) (by rw [neg_neg,zpow_natCast]; exact lb.trans scale)
      (by rw [zpow_natCast,pow_add]; exact ub.trans (mul_le_mul_of_nonneg_left scale (pow_nonneg p.le _))) eq
    have low (j) (hj : j∈b) : 0≤j+a := by have := (lu j hj).1; omega
    let B := clearWord b a
    have bd (k) (hk : k∈B) : k≤D+J+8*h := by obtain ⟨j,hj,rfl⟩ := mem_image.mp hk; have rr := (lu j hj).2; dsimp only [a] at *; omega
    have pe : realValue (binary B-X^a*M) x=0 := by
      change (binary B-X^a*M).eval₂ _ x=0; rw [eval₂_sub,eval₂_mul,eval₂_X_pow,←realValue,binary_value,clear_value b a low p.ne',eq]; exact sub_self _
    obtain ⟨c,dvd⟩ := (W.divides_iff _ _ W.positive_root).mpr pe
    have dM : M.natDegree≤D := by
      apply (natDegree_add_le _ _).trans; apply max_le
      · exact binary_degree _ (fun _ hi=>(L.cover_bounds hi).2.le)
      · rw [natDegree_X_pow]; omega
    have cB : c.natDegree≤J+8*h := by
      by_cases zero : c=0; · simp [zero]
      have dec := natDegree_mul W.monic.ne_zero zero
      have diff := (natDegree_sub_le (binary B) (X^a*M)).trans (max_le (binary_degree B bd) ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le a) dM)).trans (by dsimp only [a]; omega)))
      rw [dvd,dec,W.degree_eq] at diff; dsimp only [D] at diff; omega
    have e : binary B=X^a*M+W.f*c := by rw [←dvd]; abel
    obtain ⟨s,hs,_,Bv⟩ := L.quotient_single B c cB e
    exact ⟨s,hs,clear_eq a low (fun j hj=>by obtain ⟨i,_,e⟩ := mem_image.mp hj; change (i:ℤ)=j at e; omega) (Bv.trans (clear_integral _ _).symm)⟩
  · rintro ⟨s,hs,rfl⟩
    rw [laurent_integral,←binary_value,L.actual_word hs,realValue,eval₂_add,eval₂_mul,show W.f.eval₂ _ W.α=0 from W.positive_root,mul_zero,add_zero]; rfl
end AlgebraicWord
end SynchronousBinary.Six.Word
