import SynchronousBinary.Six.Analysis.SixPulsePeak
import SynchronousBinary.Six.Clocks.SixClockDecoding

/-! A common positive normalization for both active label choices. It is chosen
by maximizing on levels shared by every choice, after proving the varying
levels are strictly below a pulse level. The root location need not be fitted
after a matrix competitor has been chosen. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

private lemma past_active {J : Type*} (R L : J → Finset ℕ) (pulse mask : Finset ℕ) (u : ℕ) {z y : ℝ} (nz : z≠0)
    (early : ∀ j,R j⊆range u ∧ L j⊆range u) (constant : ∀ i j,packet (R i) (z^8)=packet (R j) (z^8) ∧ packet (L i) (z^8)=packet (L j) (z^8))
    (i j : J) (n : ℕ) (late : 8*u≤n) : let s := fun j=>eightRows (R j) (L j) pulse mask
      backwards (pack (s i)) z y n=backwards (pack (s j)) z y n := by
  let s := fun j=>eightRows (R j) (L j) pulse mask
  have base : prefixValue (pack (s i)) z (8*u)=prefixValue (pack (s j)) z (8*u) := by
    rw [round_packet,round_packet]; apply sum_congr rfl; intro p _; apply congrArg (_*·)
    by_cases h : p=7
    · subst p; change packet (R i∩range u) _=packet (R j∩range u) _; rw [inter_eq_left.mpr (early _).1,inter_eq_left.mpr (early _).1,(constant i j).1]
    by_cases h' : p=6
    · subst p; change packet (L i∩range u) _=packet (L j∩range u) _; rw [inter_eq_left.mpr (early _).2,inter_eq_left.mpr (early _).2,(constant i j).2]
    simp only [s,eightRows,if_neg h,if_neg h']
  have bit (n : ℕ) (lo : 8*u≤n) : n∈pack (s i) ↔ n∈pack (s j) := by
    let a : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩; let t := n/8
    have ak : 8*t+a.val=n := by dsimp [a,t]; omega
    have rd (l : J) : n∈pack (s l) ↔ t∈s l a := by have e := packed_bit (s l) a t; rwa [ak] at e
    rw [rd,rd]; have u' : t∉range u := by rw [mem_range]; omega
    have v (w : Finset ℕ) (lw : w⊆range u) : t∉w := fun e=>u' (lw e)
    by_cases h : a=7; · simpa only [s,eightRows,if_pos h] using iff_of_false (v _ (early i).1) (v _ (early j).1)
    by_cases h' : a=6; · simpa only [s,eightRows,if_neg h,if_pos h'] using iff_of_false (v _ (early i).2) (v _ (early j).2)
    simp only [s,eightRows,if_neg h,if_neg h']
  have steady : ∀ k,backwards (pack (s i)) z y (8*u+k)=backwards (pack (s j)) z y (8*u+k) := by
    intro k; induction k with
    | zero => simp only [Nat.add_zero,backwards,base]
    | succ k ih =>
      have l := backwards_step (pack (s i)) nz y (8*u+k); have r := backwards_step (pack (s j)) nz y (8*u+k)
      have e := bit (8*u+k) (Nat.le_add_right ..); simp only [e,ih] at l
      apply mul_left_cancel₀ nz; exact sub_left_injective (l.symm.trans r)
  exact (show 8*u+(n-8*u)=n by omega) ▸ steady (n-8*u)

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

theorem common_peak (hm : 2≤m) {J : Type*} (r l : J → Finset ℕ) (ref : J) (mask : Finset ℕ) (u H n : ℕ)
    (early : ∀ j,r j⊆range u ∧ l j⊆range u) (maskIn : mask⊆range (W.rounds n)) (len : 2*m^120≤H) (len' : H≤2*W.n) (gap : u+H+4*m^120≤W.rounds n)
    (same : ∀ i j,packet (r i) W.α=packet (r j) W.α ∧ packet (l i) W.α=packet (l j) W.α) :
    let k := W.rounds n; let K := 8*k; let s := fun j=>eightRows (r j) (l j) (slide (range H) u) mask
    let y := W.start k (s ref); let Y := fun j=>backwards (pack (s j)) W.gamma y
    ∃ (a : ℕ) (M : ℝ), 8*u≤a ∧ a≤K ∧ 1<M ∧ 9/2≤(W.α-1)*M ∧ (∀ j,Y j a=M) ∧
      (∀ j i, i ≤ K → 0 < Y j i ∧ Y j i ≤ M) ∧
      ∀ i t : Fin K,i≠t → ∀ c∈valueRing W.gamma,W.gamma^i.val-W.gamma^t.val≠M⁻¹*c := by
  let k := W.rounds n; let K := 8*k; let p := slide (range H) u; let s := fun j=>eightRows (r j) (l j) p mask
  let z := W.gamma; let y := W.start k (s ref); let Y := fun j i=>backwards (pack (s j)) z y i
  have z1 : 1<z := W.gamma_spec.1; have zp := zero_lt_one.trans z1
  have h0 : 0<m^120 := pow_pos (by omega) _; have H0 : 0<H := by omega
  have kp : 0<k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
  change u+H+4*m^120≤k at gap
  have sub (j) (i : Fin 8) : s j i⊆range k := by
    have uk : range u⊆range k := range_mono (by omega)
    by_cases h : i=7; · simpa only [s,eightRows,h,if_true] using (early j).1.trans uk
    by_cases h' : i=6; · simpa only [s,eightRows,if_neg h,if_pos h'] using (early j).2.trans uk
    by_cases b : i=0; · simpa only [s,eightRows,if_neg h,if_neg h',if_pos b] using maskIn
    simp only [s,eightRows,if_neg h,if_neg h',if_neg b]; intro x hx; obtain ⟨t,ht,eq⟩ := mem_slide.mp hx; have tt := mem_range.mp ht; rw [mem_range]; omega
  have bsub (j : J) : pack (s j)⊆range K := by intro v hv; obtain ⟨i,_,x⟩ := mem_biUnion.mp hv; obtain ⟨a,ha,e⟩ := mem_image.mp x; have ule := mem_range.mp (sub j i ha); change 8*a+i.val=v at e; rw [mem_range]; dsimp [K]; omega
  have all (j : J) : packet (pack (s j)) z=packet (pack (s ref)) z := by
    apply W.lane_values.mpr; intro i; by_cases a : i=7; · subst i; exact (same j ref).1
    by_cases b : i=6; · subst i; exact (same j ref).2
    simp only [s,eightRows,if_neg a,if_neg b]
  have eq (j) : (z^K-1)*y=packet (pack (s j)) z := by
    rw [all j]; change (W.gamma^(8*k)-1)*W.start k _=_; rw [pow_mul,W.gamma_spec.2.1,start,mul_comm (W.α^k-1),div_mul_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ W.gt_one kp.ne').ne')]
  have yp : 0<y := by
    have pulse : u∈s ref 1 := by change u∈slide (range H) u; exact mem_slide.mpr ⟨0,mem_range.mpr H0,by omega⟩
    have mem := (packed_bit (s ref) 1 u).mpr pulse
    exact div_pos (sum_pos' (fun t _=>pow_nonneg zp.le t) ⟨_,mem,pow_pos zp _⟩) (sub_pos.mpr (one_lt_pow₀ W.gt_one kp.ne'))
  have pos (i j) : 0<Y j i := div_pos (add_pos_of_pos_of_nonneg yp (sum_nonneg (fun t _=>pow_nonneg zp.le t))) (pow_pos zp _)
  have α4 : 4≤W.α^(m^120) := by
    have M : (2:ℝ)≤m := by exact_mod_cast hm
    exact (by norm_num : (4:ℝ)≤2^2).trans ((pow_le_pow_left₀ (by norm_num) M 2).trans W.scale_lower.le)
  have em := W.near_one hm
  have beat (j : J) : (∀ i<8*u,(W.α-1)*Y j i<4) ∧ 9/2≤(W.α-1)*Y j (8*(u+H)) := by
    have win := pulse_wins (r j) (l j) mask u H k z1 (by change W.gamma^8-1≤_; rw [W.gamma_spec.2.1]; exact em.1.le) em.2 yp.le (by omega)
      (by change 10≤(W.gamma^8)^H; rw [W.gamma_spec.2.1]; apply (le_trans _ (pow_le_pow_right₀ W.gt_one.le len)); rw [Nat.mul_comm,pow_mul]; nlinarith [α4])
      (by change 100≤(W.gamma^8)^(k-(u+H)); rw [W.gamma_spec.2.1]; apply (le_trans _ (pow_le_pow_right₀ W.gt_one.le (by omega : 4*m^120≤k-(u+H)))); rw [Nat.mul_comm,pow_mul]; exact (by norm_num : (100:ℝ)≤4^4).trans (pow_le_pow_left₀ (by norm_num) α4 4))
      (by change (z^8-1)*backwards (pack (s j)) z y K=(z^8-1)*backwards (pack (s j)) z y (8*0); rw [backwards_end _ _ _ _ zp.ne' (bsub _) (eq _),Nat.mul_zero,backwards_zero])
    simpa only [roundLevel,show z^8=W.α from W.gamma_spec.2.1] using win
  have tied (i : ℕ) (high : 8*u≤ i) (j : J) : Y j i=Y ref i := past_active r l p mask u zp.ne' early (by simpa only [show z^8=W.α from W.gamma_spec.2.1] using same) j ref i high
  have non : (Icc (8*u) K).Nonempty := ⟨8*(u+H),mem_Icc.mpr ⟨by omega,by dsimp only [K]; omega⟩⟩
  obtain ⟨a,mA,peak⟩ := Finset.exists_max_image _ (Y ref) non; obtain ⟨la,ua⟩ := mem_Icc.mp mA
  let M := Y ref a; have α1 := W.gt_one
  have lower := (beat ref).2.trans (mul_le_mul_of_nonneg_left (peak (8*(u+H)) (mem_Icc.mpr ⟨by omega,by dsimp only [K]; omega⟩)) (sub_nonneg.mpr α1.le))
  have m1 : 1<M := by change 9/2≤(W.α-1)*M at lower; by_contra! h; linarith only [lower,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr α1.le),em.1]
  refine ⟨a,M,la,ua,m1,lower,fun j=>tied _ la j,?_,?_⟩
  · intro j i cap; refine ⟨pos _ _,?_⟩; by_cases h : 8*u≤ i
    · change Y j i≤M; rw [tied i h j]; exact peak i (mem_Icc.mpr ⟨h,cap⟩)
    · have below := (beat j).1 i (lt_of_not_ge h); change 9/2≤(W.α-1)*M at lower
      exact (mul_le_mul_iff_right₀ (sub_pos.mpr α1)).mp (below.le.trans ((by norm_num : (4:ℝ)≤9/2).trans lower))
  · have sep := (W.chronological_separation u H n (K-a) H0 len' (s ref) rfl (fun i t ht=>mem_range.mp (sub ref i ht)) (Nat.sub_le ..)).2
    dsimp only [chronological] at sep; change ∀ i t : Fin K,i≠t → ∀ c∈valueRing z,z^i.val-z^t.val≠M⁻¹*c; change ∀ i t : Fin K,i≠t → ∀ c∈valueRing z,z^i.val-z^t.val≠(Y ref (K-(K-a)))⁻¹*c at sep; rwa [show K-(K-a)=a by omega] at sep
end AlgebraicWord
end SynchronousBinary.Six.Word
