import SynchronousBinary.Tsirelson.ThresholdPhysical
import SynchronousBinary.Tsirelson.WordDiagonal

/-! Selecting eight distinct case-I sites, allowing coincidences in the limiting targets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter
open scoped ComplexOrder

open scoped Topology
namespace Physical

structure Legal (d : ℕ) (j : Fin 8 → ℕ) : Prop where
  pos : ∀ i, 0 < j i
  lt : ∀ i, j i < d
  distinct : Function.Injective j
  odd : j 0 % 2 = 1
  even : ∀ i, i ≠ 0 → j i % 2 = 0

def dim (m : ℕ) := 2*m+1
def step (m : ℕ) : ℝ := 2 / (dim m : ℝ)
def half (y : ℝ) (m : ℕ) (i : Fin 8) :=
  8 * ⌊((2-y)/32) * (dim m : ℝ)⌋₊ + i.val + 1

def slot (y : Fin 8 → ℝ) (m : ℕ) (i : Fin 8) :=
  2 * half (y i) m i - if i = 0 then 1 else 0

lemma dim_top : Tendsto (fun m => (dim m : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro m
  change m ≤ dim m
  unfold dim
  omega

lemma step_zero : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp dim_top).const_mul 2

lemma half_limit {y : ℝ} (hy : y ≤ 2) (i : Fin 8) :
    Tendsto (fun m => (half y m i : ℝ) / dim m) atTop (𝓝 ((2-y)/4)) := by
  have h₁ := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ (2-y)/32 by linarith)).comp dim_top
  have h₂ := (tendsto_inv_atTop_zero.comp dim_top).const_mul ((i.val:ℝ)+1)
  have h := (h₁.const_mul 8).add h₂
  rw [mul_zero, add_zero, show (8:ℝ)*((2-y)/32)=(2-y)/4 by ring] at h
  apply h.congr'
  exact Eventually.of_forall fun m => by
    simp only [Function.comp_def, half, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

lemma slot_legal (y : Fin 8 → ℝ) (hl : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 2) :
    ∀ᶠ m in atTop, Legal (dim m) (slot y m) := by
  have h₀ (m : ℕ) (i : Fin 8) : 0 < half (y i) m i := Nat.succ_pos _
  have h₁ (i : Fin 8) : ∀ᶠ m in atTop, 2 * half (y i) m i < dim m := by
    filter_upwards [(half_limit (hu i) i).eventually
      (gt_mem_nhds (show (2-y i)/4 < 1/2 by linarith [hl i]))] with m hm
    have hd : 0 < (dim m:ℝ) := by unfold dim; positivity
    have h := (div_lt_iff₀ hd).mp hm
    exact_mod_cast (show (2:ℝ) * (half (y i) m i : ℝ) < dim m by linarith)
  filter_upwards [eventually_all.mpr h₁] with m hm
  constructor
  · intro i
    have := h₀ m i
    unfold slot
    split <;> omega
  · intro i
    exact (Nat.sub_le _ _).trans_lt (hm i)
  · intro i j he
    have hi := h₀ m i
    have hj := h₀ m j
    have h : half (y i) m i = half (y j) m j := by
      unfold slot at he
      split_ifs at he <;> omega
    apply Fin.ext
    unfold half at h
    omega
  · have := h₀ m 0
    rw [slot, if_pos rfl]
    omega
  · intro i hi
    rw [slot, if_neg hi]
    omega

def select (u : Fin 8 → ℝ) := slot (fun i => |u i|⁻¹)

lemma select_legal {u : Fin 8 → ℝ} (hu : ∀ i, 1 ≤ |u i|) :
    ∀ᶠ m in atTop, Legal (dim m) (select u m) :=
  slot_legal _ (fun i => inv_pos.mpr (by linarith [hu i])) (fun i =>
    (inv_le_one_of_one_le₀ (hu i)).trans (by norm_num))

lemma select_limit {u : Fin 8 → ℝ} (hz : u 0 = -1) (hp : ∀ i, i ≠ 0 → 1 ≤ u i)
    (i : Fin 8) :
    Tendsto (fun m => Word.site 2 (step m) (select u m i)) atTop (𝓝 ((u i)⁻¹)) := by
  have hu (j : Fin 8) : 1 ≤ |u j| := by
    by_cases h : j = 0
    · simp [h, hz]
    exact (hp j h).trans (le_abs_self _)
  have h := half_limit ((inv_le_one_of_one_le₀ (hu i)).trans (by norm_num : (1:ℝ) ≤ 2)) i
  by_cases hi : i = 0
  · subst i
    have h' := (h.const_mul 4).sub_const 2
    have hs : (4:ℝ) * ((2 - |u 0|⁻¹) / 4) - 2 = (u 0)⁻¹ := by norm_num [hz]
    rw [hs] at h'
    apply h'.congr'
    filter_upwards [select_legal hu] with m hm
    rw [Word.site, if_neg (by rw [hm.odd]; decide)]
    have h₀ : (select u m 0).succ = 2 * half |u 0|⁻¹ m 0 := by
      simp only [select, slot, if_true]
      have : 0 < half |u 0|⁻¹ m 0 := Nat.succ_pos _
      omega
    rw [← Nat.cast_succ, h₀]
    unfold step
    push_cast
    ring
  · have h' := (tendsto_const_nhds (x := (2:ℝ))).sub (h.const_mul 4)
    have hs : (2:ℝ) - 4 * ((2 - |u i|⁻¹) / 4) = (u i)⁻¹ := by
      rw [abs_of_nonneg (by linarith [hp i hi])]
      ring
    rw [hs] at h'
    apply h'.congr'
    filter_upwards [select_legal hu] with m hm
    rw [Word.site, if_pos (hm.even i hi)]
    simp only [select, slot, if_neg hi, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat, step]
    ring

end Physical
end SynchronousBinary.Tsirelson.Threshold
