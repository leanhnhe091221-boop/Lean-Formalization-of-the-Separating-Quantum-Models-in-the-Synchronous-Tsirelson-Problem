import SynchronousBinary.Six.Geometry.SixCentralWallLimit

/-! Discounted levels in the actual clock-word recursion. A run of complete
mask-only rounds drives every label to the same scalar scale. On the central
window, exact equality of the levels in the seam gives the stronger first-
order control needed for a trace over a growing number of sites. -/
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Real
open scoped Classical

lemma rounded_relax {s : Fin 8→Finset ℕ} {z y : ℝ} (z1 : 1<z) (a n : ℕ) (mask : ∀ i<n,roundWeight s z (a+i)=1) :
    roundLevel s z y (a+n)-1=(roundLevel s z y a-1)/(z^8)^n := by
  have l := round_lower (s:=s) (y:=y) z1 a n (C:=1) (fun i hi=>(mask i hi).ge)
  have u := round_upper (s:=s) (y:=y) z1 a n (C:=1) (fun i hi=>(mask i hi).le)
  linarith only [l,u]

lemma round_raw_cap {s : Fin 8→Finset ℕ} {z y : ℝ} (z1 : 1<z) {k : ℕ} (kp : 0<k)
    (close : roundLevel s z y k=roundLevel s z y 0) (weight : ∀ i<k,roundWeight s z i≤9) :
    ∀ i≤k,roundLevel s z y i≤9 := by
  have top := round_upper (s:=s) (y:=y) z1 0 k (fun i hi=>by simpa only [zero_add] using weight i hi); rw [zero_add,close] at top
  have big : 1<(z^8)^k := one_lt_pow₀ (one_lt_pow₀ z1 (by decide : 8≠0)) kp.ne'
  have start : roundLevel s z y 0≤9 := by by_contra! lt; have d := div_lt_self (sub_pos.mpr lt) big; linarith only [top,d]
  intro i ik; have up := round_upper (s:=s) (y:=y) z1 0 i (fun t ht=>by simpa only [zero_add] using weight t (ht.trans_le ik)); rw [zero_add] at up
  linarith only [up,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr start) (pow_nonneg (pow_nonneg (zero_lt_one.trans z1).le 8) i)]

lemma discounted_drift {b : Finset ℕ} {z y : ℝ} (z1 : 1≤z) (a n : ℕ) {M : ℝ}
    (bound : ∀ t≤n,0≤backwards b z y (a+t) ∧ backwards b z y (a+t)≤M) :
    |backwards b z y (a+n)-backwards b z y a|≤n*((z-1)*M+1) := by
  have zp := zero_lt_one.trans_le z1
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun t ht=>bound t (ht.trans (Nat.le_succ _)))
    have step := backwards_step b zp.ne' y (a+n); have cap := bound (n+1) le_rfl
    have eq : backwards b z y (a+(n+1))-backwards b z y (a+n)=(if a+n∈b then 1 else 0)-(z-1)*backwards b z y (a+(n+1)) := by rw [←Nat.add_assoc]; linarith only [step]
    have cap' : |backwards b z y (a+(n+1))-backwards b z y (a+n)|≤(z-1)*M+1 := by
      rw [eq,abs_le]; have lo := mul_nonneg (sub_nonneg.mpr z1) cap.1; have hi := mul_le_mul_of_nonneg_left cap.2 (sub_nonneg.mpr z1)
      split_ifs <;> constructor <;> linarith only [lo,hi]
    calc _ = |(backwards b z y (a+(n+1))-backwards b z y (a+n))+(backwards b z y (a+n)-backwards b z y a)| := by congr 1; ring
         _ ≤ _ := abs_add_le ..
         _ ≤ _ := (add_le_add cap' prev).trans_eq (by push_cast; ring)

namespace Atlas
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)
def scaledRound (i : S) (j : T) (n : ℕ) := roundLevel (A.sched i j) W.gamma (A.start i₀ j₀) n
lemma scaledRound_cap (i : S) (j : T) (n : ℕ) (nk : n≤A.k) : 0≤A.scaledRound i₀ j₀ i j n ∧ A.scaledRound i₀ j₀ i j n≤9 := by
  have kp : 0<A.k := mul_pos W.redOrder_pos (pow_pos (by decide) _); let z := W.gamma; let y := A.start i₀ j₀
  have z1 := W.gamma_spec.1; have zp := zero_lt_one.trans z1
  have close : roundLevel (A.sched i j) z y A.k=roundLevel (A.sched i j) z y 0 := by
    dsimp only [roundLevel]; rw [Nat.mul_zero,backwards_zero,show backwards (A.word i j) z y A.K=y from backwards_end _ _ _ _ zp.ne' (A.contained i j).2 (A.closing i₀ j₀ i j)]
  have pos : 0≤y := by change 0≤packet _ W.gamma/(W.α^A.k-1); exact div_nonneg (sum_nonneg (fun _ _=>pow_nonneg zp.le _)) (sub_nonneg.mpr (one_le_pow₀ W.gt_one.le))
  refine ⟨mul_nonneg (sub_nonneg.mpr (one_le_pow₀ z1.le)) (by dsimp [backwards]; exact div_nonneg (add_nonneg pos (sum_nonneg (fun _ _=>pow_nonneg zp.le _))) (pow_nonneg zp.le _)),?_⟩
  apply round_raw_cap z1 kp close _ _ nk
  intro t _; have e := (weight_bounds (right:=A.R j) (left:=A.L i) (pulse:=A.pulse) (mask:=A.mask) z1.le t).1; linarith only [e,(W.near_one A.hm).2]

lemma mask_round {i : S} {j : T} {n : ℕ} (mem : n∈A.mask) (L : n∉A.L i) (R : n∉A.R j) (p : n∉A.pulse) : roundWeight (A.sched i j) W.gamma n=1 := by
  unfold roundWeight; rw [sum_eq_single (0:Fin 8)]
  · simp [sched,eightRows,mem]
  · intro a _ ne; dsimp only [sched,eightRows]; split_ifs with e f <;> simp_all
  · simp

lemma relaxed_window {i : S} {j : T} {a : ℕ} (within : a+m^120≤A.k) (only : ∀ t<m^120,roundWeight (A.sched i j) W.gamma (a+t)=1) :
    |A.scaledRound i₀ j₀ i j (a+m^120)-1|≤9/(m:ℝ)^2 := by
  have cap := A.scaledRound_cap i₀ j₀ i j a (by omega)
  dsimp only [scaledRound] at cap
  have eq := rounded_relax (s:=A.sched i j) (y:=A.start i₀ j₀) W.gamma_spec.1 a (m^120) only
  change |roundLevel (A.sched i j) W.gamma (A.start i₀ j₀) (a+m^120)-1|≤_; rw [eq,W.gamma_spec.2.1,abs_div,abs_of_pos (pow_pos (zero_lt_one.trans W.gt_one) _)]
  apply (div_le_div_of_nonneg_right (b:=9) (abs_le.mpr ⟨by linarith only [cap.1],by linarith only [cap.2]⟩) (pow_pos (zero_lt_one.trans W.gt_one) _).le).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by have := A.hm; positivity) W.scale_lower.le
end Atlas
end SynchronousBinary.Six.Word
