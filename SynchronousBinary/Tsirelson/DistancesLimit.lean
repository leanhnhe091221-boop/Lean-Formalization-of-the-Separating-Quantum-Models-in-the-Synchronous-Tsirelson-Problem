import SynchronousBinary.Tsirelson.DistancesWindow
import SynchronousBinary.Tsirelson.DistancesIdentity
import SynchronousBinary.Tsirelson.AppendixB2Form

/-! The scaled diagonal interaction in (15.4). The later of the two
translated windows controls every mixed coefficient. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology
set_option maxHeartbeats 1200000

namespace Distances

structure Growth (n : ℕ → ℕ) (Λ : ℕ → ℝ) (L : ℝ) : Prop where
  top : Tendsto (fun a => ((2*n a+1:ℕ):ℝ)) atTop atTop
  pos : ∀ a, 0 < Λ a
  ratio : Tendsto (fun a => ((2*n a+1:ℕ):ℝ) / Λ a) atTop (𝓝 L)
  inv : Tendsto (fun a => 1 / Λ a) atTop (𝓝 0)

variable {n k m : ℕ → ℕ} {Λ : ℕ → ℝ} {L t : ℝ}
    {x y : ∀ a, Fin (2*n a + 1) → ℝ} {u v : ℤ → ℝ}

theorem kernel_bound (r j : ℕ) (b : ℝ) (hb : 0 < b) :
    |kernel r j b| ≤ 1 + ((2*r+1:ℕ):ℝ)/b := by
  by_cases hj : j ≤ 2*r
  · rw [kernel_closed r j b hj]
    have he : oddMass j = 0 ∨ oddMass j = 1 := by unfold oddMass; split <;> simp
    have h : (j:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hj
    rw [abs_le]
    push_cast
    constructor <;> rcases he with he | he <;> rw [he] <;> field_simp <;>
      linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) r]
  · have h : kernel r j b = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (by omega : ¬j ≤ 2*i+1),if_neg (by omega : ¬j ≤ 2*i),add_zero]
    rw [h,abs_zero]
    positivity

def Density (n m : ℕ → ℕ) (t : ℝ) : Prop :=
  Tendsto (fun a => (m a:ℝ) / ((2*n a+1:ℕ):ℝ)) atTop (𝓝 t)

theorem Density.top (hg : Growth n Λ L) (hm : Density n m t) (ht : 0 < t) :
    Tendsto m atTop atTop := by
  unfold Density at hm
  have h := hm.pos_mul_atTop ht hg.top
  have hd (a) : ((2*n a+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [div_mul_cancel₀ _ (hd _)] at h
  exact tendsto_natCast_atTop_iff.mp h

def slide (m : ℕ) (i : ℤ) := ((m:ℤ)+i).toNat

theorem Density.translated (hg : Growth n Λ L) (hm : Density n m t) (ht : 0 < t) (i : ℤ) :
    Density n (fun a => slide (m a) i) t := by
  unfold Density at hm ⊢
  have h := hm.add ((tendsto_const_nhds (x := (i:ℝ))).div_atTop hg.top)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(Density.top hg hm ht).eventually (eventually_ge_atTop (-i).toNat)] with a ha
  rw [← add_div]
  have he : (slide (m a) i : ℤ) = (m a:ℤ) + i := Int.toNat_of_nonneg (by omega)
  have he' : (slide (m a) i : ℝ) = (m a:ℝ) + i := by exact_mod_cast he
  rw [he']

theorem kernel_limit (hg : Growth n Λ L) (hm : Density n m t) (ht : t < 1)
    {c : ℝ} (hp : ∀ᶠ a in atTop, oddMass (m a) = c) :
    Tendsto (fun a => kernel (n a) (m a) (Λ a)) atTop (𝓝 (c + L*(1-t))) := by
  unfold Density at hm
  have h := ((tendsto_const_nhds (x:=c)).add
    (hg.ratio.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hm))).sub (hg.inv.const_mul (c+1))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [hp, hm.eventually_lt_const ht] with a ha hj
  have hd : 0 < ((2*n a+1:ℕ):ℝ) := by positivity
  have hlt : (m a:ℝ) < ((2*n a+1:ℕ):ℝ) := by simpa using (div_lt_iff₀ hd).mp hj
  have hle : m a < 2*n a+1 := by exact_mod_cast hlt
  rw [kernel_closed _ _ _ (Nat.le_of_lt_succ hle),ha]
  have hb := hg.pos a
  field_simp
  push_cast
  ring

def shiftedKernel (n k m : ℕ) (Λ : ℝ) (p : ℤ × ℤ) : ℝ :=
  kernel n (max (slide k p.1) (slide m p.2)) Λ

theorem kernel_pair_limit (hg : Growth n Λ L) (hx : Localized x k u) (hy : Localized y m v)
    {g : ℤ × ℤ → ℝ} {z : ℝ}
    (hl : ∀ p, Tendsto (fun a => shiftedKernel (n a) (k a) (m a) (Λ a) p) atTop (𝓝 (g p)))
    (hz : HasSum (fun p => u p.1 ^ 2 * v p.2 ^ 2 * g p) z) :
    Tendsto (fun a => kernelPair (x a) (y a) (Λ a)) atTop (𝓝 z) := by
  have hb : ∀ᶠ a in atTop, ∀ p, |shiftedKernel (n a) (k a) (m a) (Λ a) p| ≤ 1+(L+1) := by
    filter_upwards [hg.ratio.eventually_lt_const (by linarith : L < L+1)] with a ha p
    exact (kernel_bound _ _ _ (hg.pos a)).trans (add_le_add_right ha.le 1)
  have hh := hx.pair hy hb hl hz
  refine hh.congr' ?_
  filter_upwards with a
  simp [kernelPair,shiftedKernel,slide]

def parity (r : ℕ) (i : ℤ) : ℝ := if ((r:ℤ) + i) % 2 = 1 then 1 else 0

theorem slide_parity {r : ℕ} (hm : Tendsto m atTop atTop)
    (hp : ∀ᶠ a in atTop, m a % 2 = r) (i : ℤ) :
    ∀ᶠ a in atTop, oddMass (slide (m a) i) = parity r i := by
  filter_upwards [hp, hm.eventually (eventually_ge_atTop (-i).toNat)] with a ha hi
  unfold oddMass slide parity
  split_ifs <;> first | rfl | omega

/-- Distinct windows separated by a diverging distance. Only the parity
of the later window remains in the first part of the kernel. -/
theorem mixed_limit (hg : Growth n Λ L) (hx : Localized x k u) (hy : Localized y m v)
    (hm : Density n m t) (ht : 0 < t) (ht' : t < 1)
    (hsep : ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a)
    {r : ℕ} (hp : ∀ᶠ a in atTop, m a % 2 = r)
    (hv : ∀ i, i % 2 = 1 → v i = 0) :
    Tendsto (fun a => kernelPair (x a) (y a) (Λ a)) atTop (𝓝 (oddMass r + L*(1-t))) := by
  refine kernel_pair_limit hg hx hy (g:=fun p => parity r p.2 + L*(1-t)) ?_ ?_
  · intro p
    have h := kernel_limit hg (hm.translated hg ht p.2) ht'
      (slide_parity (hm.top hg ht) hp p.2)
    refine h.congr' ?_
    filter_upwards [hsep (p.1-p.2).toNat] with a ha
    have hle : slide (k a) p.1 ≤ slide (m a) p.2 := Int.toNat_le_toNat (by omega)
    rw [shiftedKernel,max_eq_right hle]
  · have h := (pair_sum hx.norm hy.norm).mul_right (oddMass r + L*(1-t))
    rw [one_mul] at h
    refine h.congr_fun fun p => ?_
    by_cases he : p.2 % 2 = 1
    · simp [hv _ he]
    · have he' : parity r p.2 = oddMass r := by
        unfold parity oddMass
        split_ifs <;> first | rfl | omega
      rw [he']

theorem centralParity_eq (u v : ℤ → ℝ) :
    centralParity u v = ∑' p : ℤ × ℤ, AppendixB.pathTerm u v p.1 p.2 := by
  apply tsum_congr
  intro p
  unfold AppendixB.pathTerm
  split_ifs <;> first | omega | ring

theorem central_sum (hu : HasSum (fun i => u i ^ 2) 1)
    (hv : HasSum (fun i => v i ^ 2) 1) :
    HasSum (fun p : ℤ × ℤ => u p.1 ^ 2 * v p.2 ^ 2 * parity 0 (max p.1 p.2))
      (centralParity u v) := by
  have h : Summable (fun p : ℤ × ℤ => u p.1 ^ 2 * v p.2 ^ 2 * parity 0 (max p.1 p.2)) := by
    refine (pair_sum hu hv).summable.of_norm_bounded ?_
    intro p
    have h : 0 ≤ u p.1^2 * v p.2^2 := by positivity
    unfold parity
    split <;> simp [Real.norm_eq_abs,h]
  simpa only [centralParity, parity, Nat.cast_zero, zero_add] using h.hasSum

/-- When both modes live at the same even site the first contribution
is the maximum-index parity term of (15.2). -/
theorem central_limit (hg : Growth n Λ L) (hx : Localized x k u) (hy : Localized y k v)
    (hk : Density n k t) (ht : 0 < t) (ht' : t < 1)
    (hp : ∀ᶠ a in atTop, k a % 2 = 0) :
    Tendsto (fun a => kernelPair (x a) (y a) (Λ a)) atTop (𝓝 (centralParity u v + L*(1-t))) := by
  refine kernel_pair_limit hg hx hy (g:=fun p => parity 0 (max p.1 p.2) + L*(1-t)) ?_ ?_
  · intro p
    have h := kernel_limit hg (hk.translated hg ht (max p.1 p.2)) ht'
      (slide_parity (hk.top hg ht) hp (max p.1 p.2))
    refine h.congr' ?_
    filter_upwards with a
    have he : max (slide (k a) p.1) (slide (k a) p.2) =
        slide (k a) (max p.1 p.2) := by unfold slide; omega
    rw [shiftedKernel,he]
  · have h := (central_sum hx.norm hy.norm).add
      ((pair_sum hx.norm hy.norm).mul_right (L*(1-t)))
    rw [one_mul] at h
    exact h.congr_fun fun p => mul_add _ _ _

end Distances
end SynchronousBinary.Tsirelson.Band
