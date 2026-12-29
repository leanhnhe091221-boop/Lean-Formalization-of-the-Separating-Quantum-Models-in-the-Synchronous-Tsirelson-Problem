import SynchronousBinary.Tsirelson.HornKernelOrthogonal

/-! A uniform small-kernel estimate. On the kernel all signed
even-word sums align. Their Hilbert norm grows only like the square
root of the number of lengths because different lengths are orthogonal. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder CStarAlgebra
open TracialUltrapower SmoothTrace Walk
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem packet_factor {m D : ℕ} (hm : 0 < m) (hd : 2*m ≤ D) :
    (m:ℝ) / 2 ≤ ∑ i ∈ Finset.range m, (1-1/(D:ℝ))^i := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  calc
    (m:ℝ) / 2 = ∑ _i ∈ Finset.range m, (1/2:ℝ) := by simp;ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hui : 2 * (i:ℝ) ≤ D := by
        rw [Finset.mem_range] at hi
        exact_mod_cast (show 2 * i ≤ D by omega)
      have hp : (0:ℝ) < D := by linarith
      have hl : -2 ≤ -(1/(D:ℝ)) := neg_le_neg (by rw [div_le_iff₀ hp];linarith)
      rw [sub_eq_add_neg]
      apply le_trans _ (one_add_mul_le_pow hl i)
      field_simp
      linarith

private theorem compression {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) {K Y : B} (hk : IsStarProjection K) {s : ℝ} (h : K*Y = s • K) :
    s^2 * (τ K).re ≤ ‖τ.toPreGNS Y‖^2 := by
  have le : ‖τ.toPreGNS (K*Y)‖ ≤ ‖τ.toPreGNS Y‖ :=
    (traceTwoNorm_mul_left τ K Y).trans (mul_le_of_le_one_left (norm_nonneg _) hk.norm_le)
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) le 2)
  rw [gnssq,h,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    hk.isSelfAdjoint.star_eq,hk.isIdempotentElem.eq,smul_smul,map_smul,smul_eq_mul,sq]
  exact le_rfl

private theorem packet_error {n N : ℕ} (hn : n ≤ N) :
    1 + ((3:ℝ)^N)⁻¹ * 3^n ≤ 2 := by
  have hp : 0 < (3:ℝ)^N := by positivity
  have h : ((3:ℝ)^N)⁻¹ * 3^n ≤ 1 := by
    rw [inv_mul_le_iff₀ hp,mul_one]
    exact pow_le_pow_right₀ (by norm_num) hn
  linarith

theorem kernel_estimate {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (N D₀ : ℕ), 0 < ε ∧ 0 < D₀ ∧ KernelEstimate η ε N D₀ := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (8/η)
  have hm' : 0 < (m:ℝ) := (by positivity : 0 < 8/η).trans hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  refine ⟨((3:ℝ)^(2*m))⁻¹,2*m,2*m,by positivity,by positivity,?_⟩
  intro I B _ _ _ _ τ h1 cyc D hd X P K hx hx3 ho hp hg ha hk hkg hkx
  have hupper : ‖τ.toPreGNS (packet X m)‖^2 ≤ (m:ℝ) * 2 := by
    rw [packet_norm X τ cyc ho]
    calc
      _ ≤ ∑ _i ∈ Finset.range m, (2:ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        apply (T_trace X τ h1 cyc hx hg hp ha _).trans
        rw [Finset.mem_range] at hi
        exact packet_error (by omega)
      _ = _ := by simp
  have hn := (compression τ hk (packet_kernel X hx3 hkg hkx m)).trans hupper
  have ht : 0 ≤ (τ K).re := (Complex.nonneg_iff.mp (τ.map_nonneg hk.nonneg)).1
  have hlow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (packet_factor hm₀ hd) 2) ht
  apply le_of_mul_le_mul_left _ (show 0 < ((m:ℝ)/2)^2 by positivity)
  apply (hlow.trans hn).trans
  rw [div_lt_iff₀ hη] at hm
  nlinarith [mul_lt_mul_of_pos_left hm hm']

end SynchronousBinary.Tsirelson.Weighted.Horn
