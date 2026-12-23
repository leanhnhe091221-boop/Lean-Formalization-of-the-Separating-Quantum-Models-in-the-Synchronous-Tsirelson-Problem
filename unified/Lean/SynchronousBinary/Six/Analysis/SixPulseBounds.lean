import SynchronousBinary.Six.Clocks.SixClockDecoding

/-! Per-round discounted levels and their elementary envelopes. Bounds are
uniform in all scalar label choices and in the total number of rounds. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

def roundWeight (s : Fin 8 → Finset ℕ) (z : ℝ) (n : ℕ) := ∑ i : Fin 8,z^i.val*(if n∈s i then 1 else 0)
lemma round_packet (s : Fin 8 → Finset ℕ) (z : ℝ) (n : ℕ) : prefixValue (pack s) z (8*n)=∑ i : Fin 8,z^i.val*prefixValue (s i) (z^8) n := by
  have e : pack s∩range (8*n)=pack (fun i=>s i∩range n) := by
    ext j; let i : Fin 8 := ⟨j%8,Nat.mod_lt _ (by decide)⟩; let a := j/8; have shape : 8*a+i.val=j := by dsimp [a,i]; omega
    have l := packed_bit s i a; have r := packed_bit (fun i=>s i∩range n) i a
    rw [shape] at l r; rw [mem_inter,mem_range,l,r,mem_inter,mem_range,show (a<n) ↔ j<8*n by dsimp [a]; omega]
  rw [prefixValue,e,packed_value]; rfl
lemma round_add (s : Fin 8 → Finset ℕ) (z : ℝ) (n : ℕ) : prefixValue (pack s) z (8*(n+1))=prefixValue (pack s) z (8*n)+(z^8)^n*roundWeight s z n := by
  rw [round_packet,round_packet,roundWeight,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl; intro i _; rw [prefix_succ]; ring

def roundLevel (s : Fin 8 → Finset ℕ) (z y : ℝ) (n : ℕ) := (z^8-1)*backwards (pack s) z y (8*n)
lemma round_step (s : Fin 8 → Finset ℕ) {z : ℝ} (nz : z≠0) (y : ℝ) (n : ℕ) :
    (z^8)*roundLevel s z y (n+1)=roundLevel s z y n+(z^8-1)*roundWeight s z n := by
  simp only [roundLevel,backwards,round_add,pow_mul,pow_succ]; field_simp; ring

/-- The scaled level relaxes towards the per-round weight. Includes either
sign of the initial deviation from the barrier C. -/
lemma round_upper {s : Fin 8 → Finset ℕ} {z y : ℝ} (z1 : 1<z) (a n : ℕ) {C : ℝ} (cap : ∀ i<n,roundWeight s z (a+i)≤C) :
    roundLevel s z y (a+n) ≤ C+(roundLevel s z y a-C)/(z^8)^n := by
  have pos := zero_lt_one.trans z1; have big := one_lt_pow₀ z1 (by decide : 8≠0)
  induction n with
  | zero => simp
  | succ n ih =>
    have iter := ih (fun i hi=>cap i (Nat.lt_succ_of_lt hi)); have step := round_step s pos.ne' y (a+n)
    change roundLevel s z y ((a+n)+1) ≤ C+(roundLevel s z y a-C)/(z^8)^(n+1)
    apply le_of_mul_le_mul_left (a := z^8) _ (pow_pos pos _)
    rw [step]; have bd := mul_le_mul_of_nonneg_left (cap n (Nat.lt_succ_self _)) (sub_nonneg.mpr big.le)
    calc _ ≤ C+(roundLevel s z y a-C)/(z^8)^n+(z^8-1)*C := add_le_add iter bd
         _ = _ := by rw [pow_succ]; field_simp; ring

lemma round_lower {s : Fin 8 → Finset ℕ} {z y : ℝ} (z1 : 1<z) (a n : ℕ) {C : ℝ} (cap : ∀ i<n,C≤roundWeight s z (a+i)) :
    C+(roundLevel s z y a-C)/(z^8)^n≤roundLevel s z y (a+n) := by
  have pos := zero_lt_one.trans z1; have big := one_lt_pow₀ z1 (by decide : 8≠0)
  induction n with
  | zero => simp
  | succ n ih =>
    have iter := ih (fun i hi=>cap i (Nat.lt_succ_of_lt hi)); have step := round_step s pos.ne' y (a+n)
    change C+(roundLevel s z y a-C)/(z^8)^(n+1) ≤ roundLevel s z y ((a+n)+1)
    apply le_of_mul_le_mul_left (a := z^8) _ (pow_pos pos _); rw [step]
    calc _ = C+(roundLevel s z y a-C)/(z^8)^n+(z^8-1)*C := by rw [pow_succ]; field_simp; ring
         _ ≤ _ := add_le_add iter (mul_le_mul_of_nonneg_left (cap n (Nat.lt_succ_self _)) (sub_nonneg.mpr big.le))

lemma backwards_remainder (b : Finset ℕ) {z y : ℝ} (z1 : 1≤z) (yp : 0≤y) (a n : ℕ) : backwards b z y (a+n)≤backwards b z y a+n := by
  have positive (j : ℕ) : 0≤backwards b z y j := div_nonneg (add_nonneg yp (sum_nonneg (fun _ _=>pow_nonneg (zero_le_one.trans z1) _))) (pow_nonneg (zero_le_one.trans z1) _)
  induction n with
  | zero => simp
  | succ n ih =>
    have eq := backwards_step b (zero_lt_one.trans_le z1).ne' y (a+n)
    have small := mul_le_mul_of_nonneg_right z1 (positive (a+n+1)); rw [one_mul] at small
    rw [Nat.add_succ,Nat.cast_succ]; split_ifs at eq <;> linarith only [eq,small,ih]

lemma weight_bounds {right left pulse mask : Finset ℕ} {z : ℝ} (z1 : 1≤z) (n : ℕ) :
    roundWeight (eightRows right left pulse mask) z n≤8*z^7 ∧
    (n∉pulse → roundWeight (eightRows right left pulse mask) z n≤3*z^7) ∧
    (n∈pulse → 5≤roundWeight (eightRows right left pulse mask) z n) := by
  let s := eightRows right left pulse mask
  let c (i : Fin 8) := z^i.val*(if n∈s i then 1 else 0)
  have le (i : Fin 8) : c i≤z^7 := by dsimp only [c]; split_ifs <;> first | simpa only [mul_one] using pow_le_pow_right₀ z1 (show i.val≤7 by omega) | rw [mul_zero]; exact pow_nonneg (zero_le_one.trans z1) _
  have pos (i : Fin 8) : 0≤c i := by dsimp only [c]; split_ifs <;> simp [pow_nonneg (zero_le_one.trans z1)]
  have pulseAt {i : Fin 8} (lo : 1 ≤ i.val) (hi : i.val≤5) : s i=pulse := by dsimp only [s,eightRows]; split_ifs with h h h <;> first | subst i; contradiction | subst i; norm_num at lo hi | rfl
  have eight : (∑ i,c i)=c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7 := by simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]; abel
  have first : (∑ i,c i)≤∑ _i : Fin 8,z^7 := sum_le_sum (fun i _=>le i)
  refine ⟨by change (∑ i,c i)≤_; simpa using first,?_,?_⟩
  · intro no
    have zero (i : Fin 8) (lo : 1 ≤ i.val) (hi : i.val≤5) : c i=0 := by simp [c,pulseAt lo hi,no]
    change ∑ i,c i≤_; rw [eight]; simp only [zero 1 (by decide) (by decide),zero 2 (by decide) (by decide),zero 3 (by decide) (by decide),zero 4 (by decide) (by decide),zero 5 (by decide) (by decide),add_zero]
    linarith only [le 0,le 6,le 7]
  · intro yes
    have one (i : Fin 8) (lo : 1 ≤ i.val) (hi : i.val≤5) : 1≤c i := by simp only [c,pulseAt lo hi,if_pos yes,mul_one]; exact one_le_pow₀ z1
    change 5≤∑ i,c i; rw [eight]; linarith only [one 1 (by decide) (by decide),one 2 (by decide) (by decide),one 3 (by decide) (by decide),one 4 (by decide) (by decide),one 5 (by decide) (by decide),pos 0,pos 6,pos 7]
end SynchronousBinary.Six.Word
