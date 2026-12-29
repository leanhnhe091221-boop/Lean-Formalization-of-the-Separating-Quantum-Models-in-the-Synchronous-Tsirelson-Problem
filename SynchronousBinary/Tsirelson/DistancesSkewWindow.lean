import SynchronousBinary.Tsirelson.Distances
import SynchronousBinary.Tsirelson.AppendixB2Expansion

/-! Pointwise limits in a translated window, including the disappearance
of a vector with a center escaping to either side. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology
set_option maxHeartbeats 1000000

theorem shifted_square {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1) (k : ℕ) :
    HasSum (fun i => shifted x k i ^ 2) 1 := by
  let e : Fin d → ℤ := fun i => (i.val:ℤ)-k
  have he : Function.Injective e := by
    intro i j h
    simp [e] at h
    exact Fin.ext h
  refine (he.hasSum_iff ?_).mp ?_
  · intro i hi
    unfold shifted
    split
    · exfalso
      refine hi ⟨⟨((k:ℤ)+i).toNat,by omega⟩,?_⟩
      simp only [e]
      omega
    · norm_num
  · rw [← hx]
    apply (hasSum_fintype (fun i => x i ^ 2)).congr_fun
    intro i
    simp only [Function.comp_apply,e, shifted_eq x k _ i (show
      (k:ℤ) + ((i.val:ℤ)-k) = i.val by omega)]

theorem shifted_square_le {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    (k : ℕ) (i : ℤ) : shifted x k i ^ 2 ≤ 1 := by
  simpa only [Finset.sum_singleton] using sum_le_hasSum ({i} : Finset ℤ)
    (fun j _ => sq_nonneg _) (shifted_square x hx k)

def Apart (k m : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a ∨ m a + D ≤ k a

variable {d k m : ℕ → ℕ} {x y : ∀ a, Fin (d a) → ℝ} {u v : ℤ → ℝ}

theorem Apart.symm (h : Apart k m) : Apart m k :=
  fun D => (h D).mono fun _ h' => h'.symm

theorem Localized.escape (hy : Localized y m v) (h : Apart k m) (i : ℤ) :
    Tendsto (fun a => shifted (y a) (k a) i ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun _ => hb.trans_le (sq_nonneg _)),fun b hb => ?_⟩
  have hsum : Tendsto (fun s : Finset ℤ => ∑ j ∈ s, v j ^ 2) atTop (𝓝 1) := hy.norm
  obtain ⟨s,hs⟩ := (hsum.eventually (lt_mem_nhds (by linarith : 1-b < 1))).exists
  let r (a : ℕ) := (k a:ℤ)+i-m a
  have hr : ∀ᶠ a in atTop, r a ∉ s := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih =>
      filter_upwards [ih, h ((i-j).natAbs+1)] with a ha h'
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨by unfold r; omega,ha⟩
  have hf : Tendsto (fun a => ∑ j ∈ s, shifted (y a) (m a) j ^ 2)
      atTop (𝓝 (∑ j ∈ s, v j ^ 2)) := tendsto_finsetSum _ fun j _ => (hy.lim j).pow 2
  filter_upwards [hr, hf.eventually (lt_mem_nhds hs)] with a ha ha'
  have hle := sum_le_hasSum (insert (r a) s) (fun _ _ => sq_nonneg _)
    (shifted_square (y a) (hy.unit a) (m a))
  rw [Finset.sum_insert ha] at hle
  have he : shifted (y a) (m a) (r a) = shifted (y a) (k a) i := by
    unfold shifted
    simp only [show (m a:ℤ) + r a = (k a:ℤ)+i by unfold r; omega]
  rw [he] at hle
  linarith

namespace Distances

def weightedSkew (F u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  F i * (u i * u (i+2)) * (v i^2 + 2 * v (i+1)^2 + v (i+2)^2) / 2

theorem weightedSkew_le (F u v : ℤ → ℝ) (hF : ∀ i, |F i| ≤ 4)
    (hv : ∀ i, v i ^ 2 ≤ 1) (i : ℤ) :
    |weightedSkew F u v i| ≤ 4 * (u i ^ 2 + u (i+2) ^ 2) := by
  have h1 : |u i * u (i+2)| ≤ (u i ^ 2 + u (i+2)^2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u i - u (i+2)), sq_nonneg (u i + u (i+2))]
  have h2 : |v i^2 + 2 * v (i+1)^2 + v (i+2)^2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hv i, hv (i+1), hv (i+2)]
  rw [weightedSkew,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul (hF i) h1 (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) (by positivity))
    (by norm_num))
  exact le_of_eq (by ring)

theorem skew_majorant {w : ℤ → ℝ} (hw : HasSum (fun i => w i^2) 1) :
    HasSum (fun i => 4 * (w i^2 + w (i+2)^2)) (4*(1+1)) := by
  have he : HasSum (fun i => w (i+2)^2) 1 := (Equiv.addRight (2:ℤ)).hasSum_iff.mpr hw
  exact (hw.add he).mul_left _

theorem weighted_limit (hx : Localized x k u) (hy : ∀ a, ∑ i, (y a i)^2 = 1)
    {F : ℕ → ℤ → ℝ} {s : ℕ → ℝ} {w : ℤ → ℝ} {z : ℝ}
    (hf : ∀ a i, |F a i| ≤ 4)
    (hs : ∀ a, HasSum (weightedSkew (F a) (shifted (x a) (k a)) (shifted (y a) (k a))) (s a))
    (hw : HasSum w z)
    (hl : ∀ i, Tendsto (fun a => weightedSkew (F a) (shifted (x a) (k a))
      (shifted (y a) (k a)) i) atTop (𝓝 (w i))) : Tendsto s atTop (𝓝 z) := by
  refine moving_sum hs (fun a => skew_majorant (shifted_square (x a) (hx.unit a) (k a)))
    hw (skew_majorant hx.norm) ?_ hl ?_
  · exact Eventually.of_forall fun a => weightedSkew_le _ _ _ (hf a)
      (shifted_square_le _ (hy a) _)
  · exact fun i => (((hx.lim i).pow 2).add ((hx.lim (i+2)).pow 2)).const_mul _

theorem skewTerm_eq (u v : ℤ → ℝ) (i : ℤ) :
    AppendixB.skewTerm u v i = weightedSkew (fun _ => 1) u v i := by
  unfold AppendixB.skewTerm AppendixB.skewJ AppendixB.rankOne AppendixB.zig weightedSkew
  rw [show (i+2)%2 = i%2 by omega]
  split
  · rw [show -(i+2) - -i = (-2:ℤ) by omega]
    push_cast
    ring
  · rw [show i+2-i = (2:ℤ) by omega]
    push_cast
    ring

theorem weighted_central (hx : Localized x k u) (hy : Localized y k v)
    {F : ℕ → ℤ → ℝ} {s : ℕ → ℝ}
    (hf : ∀ a i, |F a i| ≤ 4)
    (hs : ∀ a, HasSum (weightedSkew (F a) (shifted (x a) (k a)) (shifted (y a) (k a))) (s a))
    (hF : ∀ i, Tendsto (fun a => F a i) atTop (𝓝 4)) :
    Tendsto s atTop (𝓝 (4 * ∑' i, AppendixB.skewTerm u v i)) := by
  refine weighted_limit hx hy.unit hf hs
    ((AppendixB.skew_summable hx.norm hy.norm).hasSum.mul_left 4) ?_
  intro i
  have h := (((hF i).mul ((hx.lim i).mul (hx.lim (i+2)))).mul
    ((((hy.lim i).pow 2).add (((hy.lim (i+1)).pow 2).const_mul 2)).add
      ((hy.lim (i+2)).pow 2))).div_const 2
  convert h using 2 <;> first | rfl | (simp only [skewTerm_eq, weightedSkew]; ring)

theorem weighted_apart (hx : Localized x k u) (hy : Localized y m v)
    {F : ℕ → ℤ → ℝ} {s : ℕ → ℝ}
    (hf : ∀ a i, |F a i| ≤ 4)
    (hs : ∀ a, HasSum (weightedSkew (F a) (shifted (x a) (k a)) (shifted (y a) (k a))) (s a))
    (h : Apart k m) : Tendsto s atTop (𝓝 0) := by
  refine weighted_limit hx hy.unit hf hs hasSum_zero ?_
  intro i
  let g a := shifted (x a) (k a) i * shifted (x a) (k a) (i+2) *
    (shifted (y a) (k a) i^2 + 2 * shifted (y a) (k a) (i+1)^2 +
      shifted (y a) (k a) (i+2)^2) / 2
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_div] using
      (((hx.lim i).mul (hx.lim (i+2))).mul (((hy.escape h i).add
        ((hy.escape h (i+1)).const_mul 2)).add (hy.escape h (i+2)))).div_const 2
  have hh := hg.abs.const_mul 4
  rw [abs_zero,mul_zero] at hh
  have hb (a : ℕ) :
      |weightedSkew (F a) (shifted (x a) (k a)) (shifted (y a) (k a)) i| ≤ 4 * |g a| := by
    unfold weightedSkew g
    rw [mul_assoc (F a i), mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf a i) (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hh.neg) hh
    (fun a => (abs_le.mp (hb a)).1) (fun a => (abs_le.mp (hb a)).2)

end Distances
end SynchronousBinary.Tsirelson.Band
