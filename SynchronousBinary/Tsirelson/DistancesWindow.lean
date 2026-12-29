import SynchronousBinary.Tsirelson.DistancesDefs

/-! A moving finite window can be passed through a bounded sum once the
translated squared coordinates converge without loss of mass. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology
set_option maxHeartbeats 1000000

variable {ι : Type*}

theorem lower_sum {p : ℕ → ι → ℝ} {w : ℕ → ℝ} {q : ι → ℝ} {z : ℝ}
    (hp : ∀ a, HasSum (p a) (w a)) (hq : HasSum q z)
    (hn : ∀ᶠ a in atTop, ∀ i, 0 ≤ p a i)
    (hl : ∀ i, Tendsto (fun a => p a i) atTop (𝓝 (q i))) :
    ∀ b < z, ∀ᶠ a in atTop, b < w a := by
  intro b hb
  have h := (show Tendsto (fun s : Finset ι => ∑ i ∈ s, q i) atTop (𝓝 z) from hq)
  obtain ⟨s, hs⟩ := (h.eventually (lt_mem_nhds hb)).exists
  have hf : Tendsto (fun a => ∑ i ∈ s, p a i) atTop (𝓝 (∑ i ∈ s, q i)) :=
    tendsto_finsetSum _ (fun i _ => hl i)
  filter_upwards [hn, hf.eventually (lt_mem_nhds hs)] with a ha hw
  exact lt_of_lt_of_le hw (by rw [← (hp a).tsum_eq]; exact (hp a).summable.sum_le_tsum s (fun i _ => ha i))

/-- Fatou's inequality applied in both directions with moving majorants. -/
theorem moving_sum {p q : ℕ → ι → ℝ} {u v : ι → ℝ} {w : ℕ → ℝ} {z b : ℝ}
    (hp : ∀ a, HasSum (p a) (w a)) (hq : ∀ a, HasSum (q a) b)
    (hu : HasSum u z) (hv : HasSum v b)
    (hn : ∀ᶠ a in atTop, ∀ i, |p a i| ≤ q a i)
    (hl : ∀ i, Tendsto (fun a => p a i) atTop (𝓝 (u i)))
    (hm : ∀ i, Tendsto (fun a => q a i) atTop (𝓝 (v i))) :
    Tendsto w atTop (𝓝 z) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · have h := lower_sum (fun a => (hq a).add (hp a)) (hv.add hu)
      (hn.mono fun a ha i => by
        linarith only [(abs_le.mp (ha i)).1])
      (fun i => (hm i).add (hl i)) (b+c) (by linarith)
    exact h.mono fun a he => by linarith
  · have h := lower_sum (fun a => (hq a).sub (hp a)) (hv.sub hu)
      (hn.mono fun a ha i => sub_nonneg.mpr (abs_le.mp (ha i)).2)
      (fun i => (hm i).sub (hl i)) (b-c) (by linarith)
    exact h.mono fun a he => by linarith

theorem shifted_sum {d : ℕ} (x y : Fin d → ℝ) (k m : ℕ) (f : ℤ × ℤ → ℝ) :
    HasSum (fun p : ℤ × ℤ => shifted x k p.1 ^ 2 * shifted y m p.2 ^ 2 * f p)
      (∑ i, ∑ j, x i ^ 2 * y j ^ 2 * f ((i.val:ℤ)-k, (j.val:ℤ)-m)) := by
  let e : Fin d × Fin d → ℤ × ℤ := fun p => ((p.1.val:ℤ) - k, (p.2.val:ℤ) - m)
  have he : Function.Injective e := by
    intro i j hij
    simp [e] at hij
    exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  refine (he.hasSum_iff ?_).mp ?_
  · rintro ⟨i,j⟩ h
    simp only [shifted]
    split_ifs with hi hj
    · exfalso
      refine h ⟨(⟨((k:ℤ)+i).toNat,by omega⟩,⟨((m:ℤ)+j).toNat,by omega⟩), ?_⟩
      ext <;> simp only [e] <;> omega
    all_goals simp
  · have h := hasSum_fintype (fun p : Fin d × Fin d =>
      x p.1 ^ 2 * y p.2 ^ 2 * f ((p.1.val:ℤ)-k, (p.2.val:ℤ)-m))
    rw [Fintype.sum_prod_type] at h
    refine h.congr_fun fun p => ?_
    simp only [Function.comp_apply,e]
    rw [shifted_eq _ _ _ p.1 (by omega),shifted_eq _ _ _ p.2 (by omega)]

theorem pair_sum {u v : ℤ → ℝ} (hu : HasSum (fun i => u i ^ 2) 1)
    (hv : HasSum (fun i => v i ^ 2) 1) :
    HasSum (fun p : ℤ × ℤ => u p.1 ^ 2 * v p.2 ^ 2) 1 := by
  simpa only [one_mul] using hu.mul hv (hu.summable.mul_of_nonneg hv.summable
    (fun i => sq_nonneg _) (fun i => sq_nonneg _))

theorem Localized.pair {d : ℕ → ℕ} {x y : ∀ a, Fin (d a) → ℝ} {k m : ℕ → ℕ}
    {u v : ℤ → ℝ} (hx : Localized x k u) (hy : Localized y m v)
    {f : ℕ → ℤ × ℤ → ℝ} {g : ℤ × ℤ → ℝ} {z B : ℝ}
    (hb : ∀ᶠ a in atTop, ∀ p, |f a p| ≤ B)
    (hl : ∀ p, Tendsto (fun a => f a p) atTop (𝓝 (g p)))
    (hz : HasSum (fun p => u p.1 ^ 2 * v p.2 ^ 2 * g p) z) :
    Tendsto (fun a => ∑ i, ∑ j, x a i ^ 2 * y a j ^ 2 *
      f a ((i.val:ℤ)-k a, (j.val:ℤ)-m a)) atTop (𝓝 z) := by
  let W (a : ℕ) (p : ℤ × ℤ) := shifted (x a) (k a) p.1 ^ 2 * shifted (y a) (m a) p.2 ^ 2
  let w (p : ℤ × ℤ) := u p.1 ^ 2 * v p.2 ^ 2
  have hW (a) : HasSum (W a) 1 := by
    have h := shifted_sum (x a) (y a) (k a) (m a) (fun _ => 1)
    simpa only [W,mul_one,← Finset.mul_sum,hy.unit,hx.unit] using h
  have hlW (p) : Tendsto (fun a => W a p) atTop (𝓝 (w p)) :=
    ((hx.lim p.1).pow 2).mul ((hy.lim p.2).pow 2)
  refine moving_sum (fun a => shifted_sum (x a) (y a) (k a) (m a) (f a))
    (fun a => (hW a).mul_right B) hz ((pair_sum hx.norm hy.norm).mul_right B) ?_
    (fun p => (hlW p).mul (hl p)) (fun p => (hlW p).mul_const B)
  filter_upwards [hb] with a ha p
  have hw : 0 ≤ W a p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change |W a p * f a p| ≤ _
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (ha p) hw

end SynchronousBinary.Tsirelson.Band
