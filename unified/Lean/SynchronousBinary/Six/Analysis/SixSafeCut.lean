import SynchronousBinary.Six.Analysis.SixTwoLabelClock

/-! The cyclic change of origin need not preserve arbitrary binary-word
relations. Here it never cuts a finite active word, pulse lane, or omitted
mask interval: a global maximum cannot be in the interior of the repeated
pulse. The assumption on the mask is exactly that its ones cover the pulse. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Classical

private lemma strict_barrier {n j : ℕ} {z c : ℝ} {v w : ℕ → ℝ} (z1 : 1<z) (rec : ∀ i<n,z*v (i+1)=v i+(z-1)*w i)
    (closed : v n=v 0) (bound : ∀ i<n,w i≤c) (jn : j<n) (hole : w j<c) : ∀ i≤n,v i<c := by
  have pos := zero_lt_one.trans z1
  have bound_step {a : ℝ} {i : ℕ} (lt : i<n) (low : v i≤a) (weight : w i≤a) : v (i+1)≤a := by
    apply (mul_le_mul_iff_right₀ pos).mp; rw [rec i lt]; linarith only [low,mul_le_mul_of_nonneg_left weight (sub_nonneg.mpr z1.le)]
  have strict_step {a : ℝ} {i : ℕ} (lt : i<n) (low : v i<a) (weight : w i≤a) : v (i+1)<a := by
    apply (mul_lt_mul_iff_right₀ pos).mp; rw [rec i lt]; linarith only [low,mul_le_mul_of_nonneg_left weight (sub_nonneg.mpr z1.le)]
  let U := max (v 0) c
  have top (i : ℕ) (h : i≤n) : v i≤U := by
    induction i with
    | zero => exact le_max_left ..
    | succ i ih => exact bound_step (by omega) (ih (by omega)) ((bound _ (by omega)).trans (le_max_right ..))
  have strict : v (j+1)<U := by
    apply (mul_lt_mul_iff_right₀ pos).mp; rw [rec _ jn]
    linarith only [top j jn.le,mul_lt_mul_of_pos_left (hole.trans_le (le_max_right (v 0) c)) (sub_pos.mpr z1)]
  have rest (i : ℕ) (hi : j+1+i≤n) : v (j+1+i)<U := by
    induction i with
    | zero => exact strict
    | succ i ih => exact strict_step (i := j+1+i) (by omega) (ih (by omega)) ((bound _ (by omega)).trans (le_max_right ..))
  have end' := rest (n-(j+1)) (by omega); rw [Nat.add_sub_of_le jn,closed] at end'
  have start : v 0<c := by dsimp only [U] at end'; exact (lt_max_iff.mp end').resolve_left (lt_irrefl _)
  intro i hi; induction i with
  | zero => exact start
  | succ i ih => exact strict_step (by omega) (ih (by omega)) (bound _ (by omega))

/-- A checked safe cyclic cut. All five pulse lanes are over before the cut;
this is stronger than saying that the two active lanes are over before it. -/
theorem pulse_behind_cut (R L mask : Finset ℕ) (u H k a : ℕ) (u0 : 0<u) (hp : 0<H) (ends : u+H≤k) (ra : R⊆range u) (la : L⊆range u)
    (mh : slide (range H) u⊆mask) {z y : ℝ} (z1 : 1<z) (z7 : z^7≤101/100) (yp : 0<y)
    (s : Fin 8 → Finset ℕ) (defn : s=eightRows R L (slide (range H) u) mask) (closed : backwards (pack s) z y (8*k)=y)
    (peak : ∀ i≤8*k,backwards (pack s) z y i≤backwards (pack s) z y a) (low : 8*u≤a) (hi : a≤8*k) :
    8*(u+H-1)+6≤a := by
  let b := pack s; let Z := backwards b z y; let α := z^8; let P := slide (range H) u; let V := roundLevel s z y
  have zp := zero_lt_one.trans z1; have α1 : 1<α := one_lt_pow₀ z1 (by decide : 8≠0)
  have pin (j : ℕ) : j∈P ↔ u≤j ∧ j<u+H := by
    constructor
    · intro h; obtain ⟨t,ht,e⟩ := mem_slide.mp h; have := mem_range.mp ht; omega
    · rintro ⟨lo,up⟩; exact mem_slide.mpr ⟨j-u,mem_range.mpr (by omega),by omega⟩
  have bit (j : ℕ) (inP : j∈P) (i : Fin 8) : (8*j+i.val∈b) ↔ i.val<6 := by
    rw [show b=pack s from rfl,packed_bit,defn,eightRows]; have uj := (pin j).mp inP
    split_ifs with r l m
    · subst i; exact iff_of_false (fun h=>by have := mem_range.mp (ra h); omega) (by decide)
    · subst i; exact iff_of_false (fun h=>by have := mem_range.mp (la h); omega) (by decide)
    · subst i; exact iff_of_true (mh inP) (by decide)
    · exact iff_of_true inP (by have h := i.isLt; by_contra! hi; exact (show i=6 ∨ i=7 by omega).elim l r)
  let C := ∑ i : Fin 8,z^i.val*(if i.val<6 then 1 else 0)
  have weight (j : ℕ) (p : j∈P) : roundWeight s z j=C := by
    unfold roundWeight; apply sum_congr rfl; intro i _; have e := (packed_bit s i j).symm.trans (bit j p i); simp only [e]
  have wu := weight u ((pin _).mpr ⟨le_rfl,by omega⟩)
  have C5 : 5≤C := wu ▸ (defn ▸ (weight_bounds (right := R) (left := L) (mask := mask) (pulse := P) z1.le u).2.2 ((pin _).mpr ⟨le_rfl,by omega⟩))
  have less {j : ℕ} (h : j∉P) : roundWeight s z j<C := by
    have bnd : roundWeight s z j≤3*z^7 := defn ▸ (weight_bounds (right := R) (left := L) (mask := mask) (pulse := P) z1.le _).2.1 h
    linarith only [bnd,z7,C5]
  have vr : V k=V 0 := by dsimp only [V,roundLevel]; rw [closed,Nat.mul_zero,backwards_zero]
  have Ccap := strict_barrier (v := V) (w := roundWeight s z) α1 (fun i _=>round_step s zp.ne' y i) vr
    (fun j _=>by by_cases p : j∈P; exact (weight j p).le; exact (less p).le) (by omega : 0<k) (less (fun e=>by have := (pin 0).mp e; omega))
  have rises {j : ℕ} (p : j∈P) : Z (8*j)<Z (8*(j+1)) := by
    have re := round_step s zp.ne' y j; change α*V (j+1)=V j+(α-1)*roundWeight s z j at re; rw [weight j p] at re
    have lt := Ccap j (by have := (pin j).mp p; omega)
    have step : V j<V (j+1) := (mul_lt_mul_iff_right₀ (zero_lt_one.trans α1)).mp (by rw [re]; nlinarith only [mul_pos (sub_pos.mpr α1) (sub_pos.mpr lt)])
    exact (mul_lt_mul_iff_right₀ (sub_pos.mpr α1)).mp step
  have cap : ∀ i≤8*k,(z-1)*Z i<1 := by
    apply strict_barrier (v := fun i=>(z-1)*Z i) (w := fun i=>if i∈b then 1 else 0) z1
    · intro i _; have e := backwards_step b zp.ne' y i; change Z i=z*Z (i+1)-_ at e; linear_combination (1-z)*e
    · rw [show Z (8*k)=y from closed,show Z 0=y from backwards_zero ..]
    · intro i _; split_ifs <;> norm_num
    · exact (by omega : 1<8*k)
    · have hole : (1:ℕ)∉b := by have e := packed_bit s (1:Fin 8) 0; rw [defn] at e; change 1∈pack (eightRows R L P mask) ↔ 0∈P at e; intro h; have mem : 1∈pack (eightRows R L P mask) := defn ▸ h; have := (pin 0).mp (e.mp mem); omega
      rw [if_neg hole]; norm_num
  have up {i} (lt : i<8*k) (bi : i∈b) : Z i<Z (i+1) := by
    have e := backwards_step b zp.ne' y i; change Z i=z*Z (i+1)-_ at e; rw [if_pos bi] at e
    exact (mul_lt_mul_iff_right₀ zp).mp (by linarith only [e,cap i lt.le])
  have down {i} (bi : i∉b) : Z (i+1)<Z i := by
    have e := backwards_step b zp.ne' y i; change Z i=z*Z (i+1)-_ at e; rw [if_neg bi,sub_zero] at e
    have pos : 0<Z (i+1) := div_pos (add_pos_of_pos_of_nonneg yp (sum_nonneg (fun t _=>pow_nonneg zp.le t))) (pow_pos zp _)
    linarith only [e,mul_pos (sub_pos.mpr z1) pos]
  have nextPeak {j} (p : j∈P) : Z (8*j+6)=z^2*Z (8*(j+1)) := by
    have s6 := backwards_step b zp.ne' y (8*j+6); have s7 := backwards_step b zp.ne' y (8*j+7)
    have no (i : Fin 8) (lo : 6 ≤ i.val) : 8*j+i.val∉b := fun e=>by have := (bit j p i).mp e; omega
    change Z (8*j+6)=z*Z (8*j+7)-_ at s6; rw [if_neg (show 8*j+6∉b from no 6 (by decide)),sub_zero] at s6
    change Z (8*j+7)=z*Z (8*j+8)-_ at s7; rw [if_neg (show 8*j+7∉b from no 7 (by decide)),sub_zero] at s7
    rw [s6,s7,←mul_assoc,←sq,show 8*j+8=8*(j+1) by omega]
  by_contra! lt
  let j := a/8; let i : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩
  have id : 8*j+i.val=a := by dsimp [i,j]; omega
  have pj : j∈P := (pin j).mpr ⟨by omega,by omega⟩
  change ∀ i≤8*k,Z i≤Z a at peak
  by_cases l : i.val<6
  · have bi := (bit j pj i).mpr l; rw [id] at bi; have h := up (by omega : a<8*k) bi; linarith only [h,peak (a+1) (by omega)]
  · by_cases e : i.val=6
    · have next : j+1∈P := (pin _).mpr ⟨by have := (pin j).mp pj; omega,by omega⟩
      have strict := mul_lt_mul_of_pos_left (rises next) (pow_pos zp 2); rw [←nextPeak pj,←nextPeak next,show 8*j+6=a by omega] at strict
      linarith only [strict,peak (8*(j+1)+6) (by have := (pin _).mp next; omega)]
    · have e' : i.val=7 := by omega
      have no : 8*j+6∉b := fun h=>by have := (bit j pj 6).mp h; norm_num at this
      have d := down no; change Z (8*j+7)<Z (8*j+6) at d; rw [←e',id] at d; linarith only [d,peak (8*j+6) (by omega)]
end SynchronousBinary.Six.Word
