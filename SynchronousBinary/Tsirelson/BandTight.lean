import SynchronousBinary.Tsirelson.BandSelector
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Tightness in the two moving windows. A common summable majorant can be
used in either window after clipping at the reciprocal square bound. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

def Tight (f : Filter ℕ) (x : VecSeq) (g h : ℕ → ℤ) : Prop :=
  ∃ B : ℝ, ∀ᶠ a in f, ∀ r : ℤ,
    min |(r:ℝ)-g a| |(r:ℝ)-h a| * |read (x a) r| ≤ B

def WindowLimit (f : Filter ℕ) (x : VecSeq) (g : ℕ → ℤ) (u : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, Tendsto (fun a => read (x a) (g a+i)) f (𝓝 (u i))

variable {f : Filter ℕ} {x : VecSeq} {g h : ℕ → ℤ} {u v : ℤ → ℝ}

theorem window_compact (U : Ultrafilter ℕ) (x : VecSeq) (g : ℕ → ℤ) (B : ℝ)
    (hx : ∀ᶠ a in (U:Filter ℕ), ∑ i, x a i ^ 2 ≤ B ^ 2) :
    ∃ u : ℤ → ℝ, WindowLimit (U:Filter ℕ) x g u := by
  let y i a := read (x a) (g a+i)
  have h (i : ℤ) : ∃ t, Tendsto (y i) (U:Filter ℕ) (𝓝 t) := by
    have hm : (U.map (y i) : Filter ℝ) ≤ 𝓟 (Set.Icc (-|B|) |B|) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact hx.mono fun a ha => abs_le.mp (read_bound (x a) _ ha)
    obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
    exact ⟨t,ht⟩
  choose u hu using h
  exact ⟨u,hu⟩


theorem WindowLimit.bounded [f.NeBot] (hu : WindowLimit f x g u) {B : ℝ}
    (hx : ∀ᶠ a in f, ∑ i, x a i ^ 2 ≤ B ^ 2) :
    Summable (fun i => u i ^ 2) ∧ (∑' i, u i ^ 2) ≤ B^2 := by
  have h (s : Finset ℤ) : ∑ i ∈ s, u i ^ 2 ≤ B^2 := by
    refine le_of_tendsto (tendsto_finsetSum s fun i _ => (hu i).pow 2) ?_
    filter_upwards [hx] with a ha
    have h' := read_sq (x a) (g a)
    exact (h'.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (h'.tsum_eq.le.trans ha)
  have hs := summable_of_sum_le (fun i => sq_nonneg (u i)) h
  exact ⟨hs,le_of_tendsto' hs.hasSum h⟩

def cap (B : ℝ) (i : ℤ) := (if i=0 then 1 else 0) + B^2 * (1 / (i:ℝ)^2)

theorem cap_sum (B : ℝ) : Summable (cap B) :=
  ((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).add
    ((Real.summable_one_div_int_pow.mpr (show 1<2 by decide)).mul_left _)

theorem cap_nn (B : ℝ) (i : ℤ) : 0 ≤ cap B i := by unfold cap; split <;> positivity

theorem cap_bound {B x : ℝ} {i : ℤ} (h : |(i:ℝ)| * |x| ≤ B) (hx : |x| ≤ 1) :
    x^2 ≤ cap B i := by
  by_cases e : i=0
  · subst i; simp [cap]; nlinarith [sq_abs x,abs_nonneg x]
  have hi : 0 < (i:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast e)
  simp only [cap,e,if_false,zero_add,← mul_div_assoc,mul_one,le_div_iff₀ hi]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,sq_abs,mul_comm] at h'
  exact h'


def clip (B : ℝ) (y : ℤ → ℝ) (i : ℤ) := min (y i ^ 2) (cap B i)

theorem clip_nn (B : ℝ) (y : ℤ → ℝ) (i : ℤ) : 0 ≤ clip B y i :=
  le_min (sq_nonneg _) (cap_nn _ _)

theorem clip_bound (B : ℝ) (y : ℤ → ℝ) (i : ℤ) : ‖clip B y i‖ ≤ cap B i := by
  rw [Real.norm_eq_abs,abs_of_nonneg (clip_nn _ _ _)]
  exact min_le_right _ _

theorem clip_sum (B : ℝ) (y : ℤ → ℝ) : Summable (clip B y) :=
  Summable.of_norm_bounded (cap_sum B) (clip_bound B y)

theorem clip_limit (B : ℝ) (hu : WindowLimit f x g u) :
    Tendsto (fun a => ∑' i, clip B (fun j => read (x a) (g a+j)) i) f
      (𝓝 (∑' i, clip B u i)) :=
  tendsto_tsum_of_dominated_convergence (cap_sum B)
    (fun i => ((hu i).pow 2).min tendsto_const_nhds) (.of_forall fun _ => clip_bound B _)

theorem clipped_majorizes {m : ℕ} (x : Fin (dim m) → ℝ) (g h : ℤ) (B : ℝ)
    (hx : ∑ i, x i ^ 2 = 1)
    (he : ∀ r : ℤ, min |(r:ℝ)-g| |(r:ℝ)-h| * |read x r| ≤ B) :
    1 ≤ (∑' i, clip B (fun j => read x (g+j)) i) + (∑' i, clip B (fun j => read x (h+j)) i) := by
  let G := clip B (fun j => read x (g+j))
  let H := clip B (fun j => read x (h+j))
  let σ (n : ℤ) := Equiv.addLeft (-n)
  have ha (r : ℤ) : |read x r| ≤ 1 := by
    simpa using read_bound x r (B:=1) (by simpa using hx.le)
  have ht : HasSum (fun i => read x i ^ 2) 1 := by simpa only [zero_add,hx] using read_sq x 0
  rw [← ht.tsum_eq,← (σ g).tsum_eq G,← (σ h).tsum_eq H]
  have hg : Summable (fun i => G (σ g i)) := (σ g).summable_iff.mpr (clip_sum _ _)
  have hh : Summable (fun i => H (σ h i)) := (σ h).summable_iff.mpr (clip_sum _ _)
  rw [← hg.tsum_add hh]
  apply ht.summable.tsum_le_tsum _ (hg.add hh)
  intro i
  have hi := he i
  rcases le_total |(i:ℝ)-g| |(i:ℝ)-h| with h₁|h₂
  · rw [min_eq_left h₁] at hi
    apply le_add_of_le_of_nonneg _ (clip_nn _ _ _)
    apply le_min
    · simp [σ]
    · apply cap_bound _ (ha i)
      simpa only [σ,Equiv.coe_addLeft,Int.cast_add,Int.cast_neg,add_comm (-(g:ℝ)),sub_eq_add_neg]
        using hi
  · rw [min_eq_right h₂] at hi
    apply le_add_of_nonneg_of_le (clip_nn _ _ _) _
    apply le_min
    · simp [σ]
    · apply cap_bound _ (ha i)
      simpa only [σ,Equiv.coe_addLeft,Int.cast_add,Int.cast_neg,add_comm (-(h:ℝ)),sub_eq_add_neg]
        using hi


theorem Tight.mass [f.NeBot] (ht : Tight f x g h) (hx : ∀ a, ∑ i, x a i ^ 2 = 1)
    (hu : WindowLimit f x g u) (hv : WindowLimit f x h 0) :
    HasSum (fun i => u i ^ 2) 1 := by
  obtain ⟨B,hB⟩ := ht
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds ((clip_limit B hu).add (clip_limit B hv))
    (hB.mono fun a ha => clipped_majorizes _ _ _ _ (hx a) ha)
  have hz : ∀ i, clip B 0 i = 0 := fun i => by
    simp [clip,cap_nn]
  simp only [hz,tsum_zero,add_zero] at h
  obtain ⟨hs,hb⟩ := hu.bounded (B:=1) (.of_forall fun a => by simpa using (hx a).le)
  rw [one_pow] at hb
  have he := le_antisymm hb (h.trans ((clip_sum B u).tsum_le_tsum (fun i => min_le_left _ _) hs))
  exact he ▸ hs.hasSum

end SynchronousBinary.Tsirelson.Band

