import SynchronousBinary.Six.Clocks.SixWordRootBounds
import Mathlib.FieldTheory.Minpoly.Field

/-! An explicit cofinal choice of the manuscript's scale: h=m^120, b=40h.
The root bounds are stated as powers, which avoid any asymptotic constants.
In particular (α−1)h < m^8 while α^h > m². -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset Set
open scoped Polynomial Classical

def realValue (p : ℤ[X]) (x : ℝ) := p.eval₂ (Int.castRingHom ℝ) x

/-- Data held simultaneously by *one* polynomial and its positive root. -/
structure AlgebraicWord (m N : ℕ) where
  n : ℕ
  s : Finset ℕ
  α : ℝ
  degree_large : max N (10*(40*m^120))<n
  interior : ∀ i : ℕ, i∈s → 0 < i ∧ i < 2*n
  symmetric : ∀ k≤2*n,k∈s ↔ 2*n-k∈s
  ends : ∀ k : ℕ, 0 < k → k≤8*(40*m^120) → (k∈s ↔ mask (40*m^120) k)
  monic : (signedWord (2*n) s).Monic
  degree_eq : (signedWord (2*n) s).natDegree=2*n
  reciprocal : (signedWord (2*n) s).reverse=signedWord (2*n) s
  irreducible_rat : Irreducible ((signedWord (2*n) s).map (Int.castRingHom ℚ))
  irreducible_mod2 : Irreducible ((signedWord (2*n) s).map (Int.castRingHom Bit))
  positive_root : realValue (signedWord (2*n) s) α=0
  neg_root : ∃ β : ℝ,β<0 ∧ realValue (signedWord (2*n) s) β=0
  gt_one : 1<α
  scale_lower : (m:ℝ)^2<α^(m^120)
  scale_upper : α^(m^120)<(m:ℝ)^8
  small_step : (m^120:ℕ)*(α-1)<(m:ℝ)^8

lemma reciprocal_value {f : ℤ[X]} (rev : f.reverse=f) {x : ℝ} (nz : x≠0) (root : realValue f x=0) : realValue f x⁻¹=0 := by
  let _ := invertibleOfNonzero nz
  simpa only [invOf_eq_inv,rev,realValue] using (eval₂_reverse_eq_zero_iff (Int.castRingHom ℝ) x f).mpr root

theorem exists_algebraic_word (m N : ℕ) (hm : 2≤m) : Nonempty (AlgebraicWord m N) := by
  let H := m^120; let M : ℝ := m
  have m2 : 2≤M := by dsimp [M]; exact_mod_cast hm
  have mp : 0<M := by linarith
  have m1 : 1≤M := by linarith
  have h0 : 0<H := pow_pos (by omega) _; have hR : (0:ℝ)<H := by exact_mod_cast h0
  let t := ((M^2)⁻¹)^((H:ℝ)⁻¹); let u := t^4
  have t0 : 0<t := Real.rpow_pos_of_pos (by positivity) _
  have tH : t^H=(M^2)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) h0.ne'
  have t1 : t<1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by nlinarith)) (by positivity)
  have u0 : 0<u := pow_pos t0 _
  have ut : u<t := by simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ t0 t1 (by decide : 1<4)
  have tpow (k : ℕ) : t^(k*H)=(M^(2*k))⁻¹ := by rw [Nat.mul_comm k H,pow_mul,tH,inv_pow,←pow_mul]
  have upow (k : ℕ) : u^(k*H)=(M^(8*k))⁻¹ := by dsimp only [u]; rw [←pow_mul,←Nat.mul_assoc,tpow]; congr 2; omega
  have th : t^H≤1/2 := by rw [tH,one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have uh : u^H≤1/2 := (pow_le_pow_left₀ u0.le ut.le _).trans th
  have hc : (H:ℝ)=M^120 := by dsimp [H,M]; push_cast; rfl
  have left : 2<(20*H:ℕ)*t^(60*H) := by rw [tpow]; push_cast; rw [hc]; field_simp; nlinarith [pow_pos mp 120]
  have neg : 2+2*(H:ℝ)*t^(40*H)<(5*H:ℕ)*t^(30*H) := by
    rw [tpow,tpow,hc]; push_cast; rw [hc]
    have a : M^120*(M^80)⁻¹=M^40 := by rw [show M^120=M^40*M^80 by ring,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ mp.ne'),mul_one]
    have b : M^120*(M^60)⁻¹=M^60 := by rw [show M^120=M^60*M^60 by ring,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ mp.ne'),mul_one]
    rw [mul_assoc,a,mul_assoc,b]; linarith only [one_le_pow₀ m1 (n := 40),pow_le_pow_right₀ m1 (by decide : 40≤60)]
  have right : 2*(H:ℝ)*u^(20*H)<1 := by
    rw [upow,hc]; norm_num; rw [←div_eq_mul_inv]; apply (div_lt_one (pow_pos mp _)).mpr
    have high : 2<M^40 := by have lo := pow_le_pow_right₀ m1 (by decide : 2≤40); nlinarith [lo]
    calc _ < M^40*M^120 := mul_lt_mul_of_pos_right high (pow_pos mp _)
         _ = _ := by ring
  obtain ⟨n,nb,s,int,sy,ends,mn,deg,rev,_,ir,ir₂⟩ := clock_polynomial (40*H) N
  obtain ⟨⟨z,⟨zlo,zhi⟩,he⟩,⟨β,bb,be⟩⟩ := root_tests n H s (fun i hi=>(int i hi).1) ends u0 ut t1 th uh left neg right
  have nz : 0<z := u0.trans zlo
  have sz : realValue (signedWord (2*n) s) z=0 := by rwa [realValue,eval₂_eq_eval_map]
  have gt : 1<z⁻¹ := by rw [←one_div]; exact (one_lt_div nz).mpr (zhi.trans t1)
  have le : M^2<z⁻¹^H := by rw [inv_pow,←inv_inv (M^2),←tH]; exact inv_strictAnti₀ (pow_pos nz _) (pow_lt_pow_left₀ zhi nz.le h0.ne')
  have hi : z⁻¹^H<M^8 := by
    have us : u^H=(M^8)⁻¹ := by simpa only [one_mul,mul_one] using upow 1
    rw [inv_pow,←inv_inv (M^8),←us]; exact inv_strictAnti₀ (pow_pos u0 _) (pow_lt_pow_left₀ zlo u0.le h0.ne')
  have sm := one_add_mul_sub_le_pow (a := z⁻¹) (by linarith : -1≤z⁻¹) H
  exact ⟨⟨n,s,z⁻¹,nb,int,sy,ends,mn,deg,rev,ir,ir₂,reciprocal_value rev nz.ne' sz,⟨β,bb.2.trans (neg_lt_zero.mpr u0),by rwa [realValue,eval₂_eq_eval_map]⟩,gt,le,hi,by linarith only [hi,sm]⟩⟩

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
abbrev f := signedWord (2*W.n) W.s
lemma inv_root : realValue W.f W.α⁻¹=0 := reciprocal_value W.reciprocal (zero_lt_one.trans W.gt_one).ne' W.positive_root
private lemma aeval_rat (p : ℤ[X]) (z : ℝ) : aeval z (p.map (Int.castRingHom ℚ))=realValue p z := by
  rw [aeval_def,eval₂_map]; rfl
lemma minpoly (z : ℝ) (root : realValue W.f z=0) : W.f.map (Int.castRingHom ℚ)=_root_.minpoly ℚ z :=
  minpoly.eq_of_irreducible_of_monic W.irreducible_rat ((aeval_rat _ _).trans root) (W.monic.map _)
/-- All algebraic relations at the positive root are precisely the integer
multiples of this particular signed polynomial. -/
lemma divides_iff (g : ℤ[X]) (z : ℝ) (root : realValue W.f z=0) : W.f∣g ↔ realValue g z=0 := by
  constructor
  · rintro ⟨h,rfl⟩; rw [realValue,eval₂_mul,show W.f.eval₂ _ z=0 from root,zero_mul]
  · intro hz; apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast W.f g W.monic.isPrimitive).mpr
    rw [W.minpoly z root]; exact _root_.minpoly.dvd ℚ z ((aeval_rat g z).trans hz)
lemma conjugate_value (g : ℤ[X]) : realValue g W.α=0 ↔ realValue g W.α⁻¹=0 := (W.divides_iff g _ W.positive_root).symm.trans (W.divides_iff g _ W.inv_root)
end AlgebraicWord
end SynchronousBinary.Six.Word
