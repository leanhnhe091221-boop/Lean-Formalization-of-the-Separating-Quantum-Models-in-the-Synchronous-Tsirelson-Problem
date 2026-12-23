import SynchronousBinary.Six.Analysis.SixSpatialBands

/-! Shared reference scale for constant-coefficient replacement. All labels
agree exactly at the inter-word seam. Local mask-only runs give an explicit
uniform comparison with the reference for the distant auxiliary windows. -/
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Real
open scoped Classical

lemma AlgebraicWord.step_rate {m N : ℕ} (W : AlgebraicWord m N) (hm : 2≤m) :
    (m:ℝ)^112*(W.α-1)<1 ∧ W.gamma-1≤W.α-1 := by
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have small := W.small_step; push_cast at small
  have s : (m:ℝ)^8*(m^112*(W.α-1))<m^8*1 := by rw [←mul_assoc,←pow_add,mul_one]; exact small
  have zz : W.gamma≤W.gamma^8 := by simpa only [pow_one] using pow_le_pow_right₀ W.gamma_spec.1.le (by decide : 1≤8)
  exact ⟨(mul_lt_mul_iff_right₀ (pow_pos mp 8)).mp s,sub_le_sub_right (zz.trans_eq W.gamma_spec.2.1) 1⟩

namespace Atlas
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)
def Y (i : S) (j : T) (n : ℕ) := backwards (A.word i j) W.gamma (A.start i₀ j₀) n
lemma seam_equal (i : S) (j : T) : A.Y i₀ j₀ i j (8*A.c)=A.Y i₀ j₀ i₀ j₀ (8*A.c) := by
  have left (i : S) : A.L i∩range A.c=∅ := eq_empty_iff_forall_notMem.mpr (fun t h=>by obtain ⟨l,r⟩ := mem_inter.mp h; exact (not_lt_of_ge (A.shape.2 i t l).1) (mem_range.mp r))
  dsimp [Y,backwards]; rw [round_packet,round_packet]; congr 2; apply sum_congr rfl; intro d _; apply congrArg (_*·)
  by_cases e : d=7
  · subst d; change packet (A.R j∩range A.c) _=packet (A.R j₀∩range A.c) _; rw [inter_eq_left.mpr (A.shape.1 j),inter_eq_left.mpr (A.shape.1 j₀),W.gamma_spec.2.1]; exact A.same.1 ..
  by_cases f : d=6
  · subst d; change packet (A.L i∩range A.c) _=packet (A.L i₀∩range A.c) _; rw [left,left]
  · simp only [sched,eightRows,if_neg e,if_neg f]

lemma maximum_scale {a : ℕ} (ak : a≤A.K) {M : ℝ} (root : A.Y i₀ j₀ i₀ j₀ a=M) : (W.α-1)*M≤10 := by
  let z := W.gamma; let y := A.start i₀ j₀; let b := A.word i₀ j₀; have zp := W.gamma_spec.1
  have kp : 0<A.k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
  have yp : 0≤y := by change 0≤packet _ W.gamma/(W.α^A.k-1); exact div_nonneg (sum_nonneg (fun _ _=>pow_nonneg (zero_lt_one.trans zp).le _)) (sub_nonneg.mpr (one_le_pow₀ W.gt_one.le))
  have k : a/8≤A.k := by change a≤8*A.k at ak; omega
  have cap := (A.scaledRound_cap i₀ j₀ i₀ j₀ _ k).2; change (z^8-1)*backwards b z y (8*(a/8))≤9 at cap
  have e := backwards_remainder b zp.le yp (8*(a/8)) (a%8); rw [Nat.div_add_mod] at e
  change backwards b z y a=M at root; rw [root] at e; have hr : (a%8:ℕ)<8 := Nat.mod_lt _ (by decide)
  have hreal : ((a%8:ℕ):ℝ)≤8 := by exact_mod_cast hr.le
  have ha := W.gt_one; have em := (W.near_one A.hm).1; rw [show z^8=W.α from W.gamma_spec.2.1] at cap
  linarith only [cap,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr ha.le),mul_le_mul_of_nonneg_left hreal (sub_nonneg.mpr ha.le),em]

lemma drift {i : S} {j : T} {M : ℝ} (bound : A.Bounds i₀ j₀ M) {v w d : ℕ} (vk : v≤A.K) (wk : w≤A.K) (vw : v≤w+d) (wv : w≤v+d) {scale : ℝ} (sc : 0≤scale) :
    |scale*(A.Y i₀ j₀ i j v-A.Y i₀ j₀ i j w)|≤d*(scale*((W.gamma-1)*M+1)) := by
  have forward {x t : ℕ} (K : x+t≤A.K) (td : t≤d) : |scale*(A.Y i₀ j₀ i j (x+t)-A.Y i₀ j₀ i j x)|≤d*(scale*((W.gamma-1)*M+1)) := by
    have e := discounted_drift (b:=A.word i j) (y:=A.start i₀ j₀) W.gamma_spec.1.le x t (M:=M) (fun a ha=>⟨(bound i j _ (by omega)).1.le,(bound i j _ (by omega)).2⟩)
    rw [abs_mul,abs_of_nonneg sc]; have bm := (bound i j 0 (Nat.zero_le _)).1.trans_le (bound i j 0 (Nat.zero_le _)).2
    exact (mul_le_mul_of_nonneg_left e sc).trans (by calc _ = (t:ℝ)*(scale*((W.gamma-1)*M+1)) := by ring
                                                         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr td) (by positivity [sub_nonneg.mpr W.gamma_spec.1.le]))
  by_cases le : w≤v
  · simpa only [Nat.add_sub_of_le le] using forward (x:=w) (t:=v-w) (by omega) (by omega)
  · have le := Nat.le_of_not_ge le; rw [show scale*(A.Y i₀ j₀ i j v-A.Y i₀ j₀ i j w)= -(scale*(A.Y i₀ j₀ i j w-A.Y i₀ j₀ i j v)) by ring,abs_neg]
    simpa only [Nat.add_sub_of_le le] using forward (x:=v) (t:=w-v) (by omega) (by omega)

/-- The stronger O(d·(α−1)) branch-uniform central estimate, as opposed
to the coarser O(m⁻²) absolute estimate for distant auxiliary windows. -/
lemma central_scale {M : ℝ} (mp : 0<M) (sc : 9/2≤(W.α-1)*M) (bound : A.Bounds i₀ j₀ M) {i : S} {j : T} {n d : ℕ}
    (nk : n≤A.K) (ns : n≤8*A.c+d) (sn : 8*A.c≤n+d) :
    |A.Y i₀ j₀ i j n/M-A.Y i₀ j₀ i₀ j₀ (8*A.c)/M|≤2*d*(W.α-1) := by
  have kk : 8*A.c≤A.K := by have hb := A.leftBound; have hc := A.clear; have hk : A.u+A.H≤A.k := A.period; change 8*A.c≤8*A.k; omega
  have drift := A.drift i₀ j₀ (i:=i) (j:=j) bound nk kk ns sn (inv_nonneg.mpr mp.le)
  rw [A.seam_equal i₀ j₀ i j] at drift
  have val : M⁻¹≤W.α-1 := (inv_le_iff_one_le_mul₀ mp).mpr (by linarith only [sc])
  have diff := (W.step_rate A.hm).2
  have mul : M⁻¹*((W.gamma-1)*M+1)=(W.gamma-1)+M⁻¹ := by field_simp
  rw [mul] at drift; simp only [←div_eq_inv_mul,sub_div] at drift
  exact drift.trans (by linarith only [mul_le_mul_of_nonneg_left val (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg (α:=ℝ) d)])
end Atlas
end SynchronousBinary.Six.Word
