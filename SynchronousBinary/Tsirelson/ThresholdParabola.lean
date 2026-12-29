import SynchronousBinary.Tsirelson.ThresholdVariation

/-! Two coefficient limits. First let the weights tend to one, then take odd dimensions to infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter
open scoped ComplexOrder

open scoped Topology
namespace Physical

def Nearby (m : ℕ) (j : Fin 8 → ℕ) : Prop :=
  ∃ a b h g : ℕ → ℝ, Tendsto a atTop (𝓝 2) ∧ Tendsto b atTop (𝓝 (step m)) ∧
    ∀ k, b k ≠ 0 ∧ h k ≠ 0 ∧ g k ≠ 0 ∧ Directions (a k) (b k) (h k) (g k) j

/-- The physical input from §§9–10, with (10.9) only for the original
physical parameters. No parabolic or unconstrained transfer is assumed. -/
def PhysicalInput : Prop :=
  ∀ᶠ m in atTop, ∀ j, Legal (dim m) j → Nearby m j

lemma kernel_limit {α : Type*} {l : Filter α} [l.NeBot] {p q : α → Fin 8 → ℝ}
    {x y : Fin 8 → ℝ} (a b c : ℝ)
    (hx : ∀ i, Tendsto (fun m => p m i) l (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun m => q m i) l (𝓝 (y i)))
    (h : ∀ᶠ m in l, Good (kernel a b c (p m) (q m))) :
    Good (kernel a b c x y) := by
  apply Good.limit h
  intro i j
  exact ((((hx i).const_mul a).mul (hx j)).add
    ((((hx i).mul (hy j)).add ((hy i).mul (hx j))).const_mul b)).add
    (((hy i).const_mul c).mul (hy j))

lemma Nearby.equal {m : ℕ} {j : Fin 8 → ℕ} (h : Nearby m j)
    (h₀ : ∀ i, Word.site 2 (step m) (j i) ≠ 0)
    (h₁ : ∀ i, step m - Word.site 2 (step m) (j i) ≠ 0) (A B D : ℝ) :
    Good (kernel A B D (first 2 (step m) j) (second 2 (step m) j)) := by
  obtain ⟨a,b,h,g,ha,hb,hd⟩ := h
  have hs (i : Fin 8) :
      Tendsto (fun k => Word.site (a k) (b k) (j i)) atTop
        (𝓝 (Word.site 2 (step m) (j i))) := by
    unfold Word.site
    split_ifs
    · exact ha.sub (hb.const_mul _)
    · exact (hb.const_mul _).sub ha
  refine kernel_limit (l := atTop) (p := fun k => first (a k) (b k) j)
    (q := fun k => second (a k) (b k) j) _ _ _ ?_ ?_ ?_
  · intro i
    exact tendsto_const_nhds.div (hs i) (h₀ i)
  · intro i
    exact tendsto_const_nhds.div (hb.sub (hs i)) (h₁ i)
  exact Eventually.of_forall fun k =>
    (hd k).2.2.2.all_forms (hd k).1 (hd k).2.1 (hd k).2.2.1 A B D

def curved (b : ℝ) (p : Fin 8 → ℝ) (i : Fin 8) := (p i)^2 / (1 - b * p i)

lemma change_column {b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0) (hbx : b-x ≠ 0) :
    (1/x)^2 / (1 - b * (1/x)) = -(1/x + 1/(b-x))/b := by
  have h : 1 - b * (1/x) ≠ 0 := by
    rw [mul_one_div, sub_ne_zero]
    intro he
    apply hbx
    exact sub_eq_zero.mpr (by simpa using ((eq_div_iff hx).mp he).symm)
  rw [div_eq_iff h]
  field_simp
  ring

lemma Nearby.curve {m : ℕ} {j : Fin 8 → ℕ} (h : Nearby m j)
    (h₀ : ∀ i, Word.site 2 (step m) (j i) ≠ 0)
    (h₁ : ∀ i, step m - Word.site 2 (step m) (j i) ≠ 0) (A B D : ℝ) :
    Good (kernel A B D (first 2 (step m) j) (curved (step m) (first 2 (step m) j))) := by
  let b := step m
  have hb : step m ≠ 0 := by unfold step dim; positivity
  have he : kernel A B D (first 2 (step m) j) (curved (step m) (first 2 (step m) j)) =
      kernel (A - 2*B/b + D/b^2) (D/b^2 - B/b) (D/b^2)
        (first 2 (step m) j) (second 2 (step m) j) := by
    funext i k
    simp only [kernel, W, first, second, curved, change_column hb (h₀ i) (h₁ i),
      change_column hb (h₀ k) (h₁ k)]
    unfold b
    ring
  rw [he]
  exact h.equal h₀ h₁ _ _ _

theorem PhysicalInput.parabola (h : PhysicalInput) {u : Fin 8 → ℝ}
    (hz : u 0 = -1) (hp : ∀ i, i ≠ 0 → 1 ≤ u i) (a b c : ℝ) :
    Good (parabolic a b c u) := by
  have hu (i : Fin 8) : 1 ≤ |u i| := by
    by_cases hi : i = 0
    · simp [hi, hz]
    exact (hp i hi).trans (le_abs_self _)
  have hn (i : Fin 8) : (u i)⁻¹ ≠ 0 := inv_ne_zero (abs_pos.mp (by linarith [hu i]))
  let p (m : ℕ) := first 2 (step m) (select u m)
  have h₁ (i : Fin 8) : Tendsto (fun m => p m i) atTop (𝓝 (u i)) := by
    simpa only [p, first, one_div, inv_inv] using (select_limit hz hp i).inv₀ (hn i)
  have h₂ (i : Fin 8) :
      Tendsto (fun m => curved (step m) (p m) i) atTop (𝓝 ((u i)^2)) := by
    have he : Tendsto (fun m => 1 - step m * p m i) atTop (𝓝 1) := by
      simpa only [zero_mul, sub_zero] using (step_zero.mul (h₁ i)).const_sub 1
    rw [← div_one ((u i)^2)]
    exact ((h₁ i).pow 2).div he one_ne_zero
  have h₃ (i : Fin 8) : ∀ᶠ m in atTop,
      Word.site 2 (step m) (select u m i) ≠ 0 ∧
      step m - Word.site 2 (step m) (select u m i) ≠ 0 :=
    ((select_limit hz hp i).eventually (eventually_ne_nhds (hn i))).and
      ((step_zero.sub (select_limit hz hp i)).eventually
        (eventually_ne_nhds (sub_ne_zero.mpr (hn i).symm)))
  refine kernel_limit (p := p) (q := fun m => curved (step m) (p m)) a b c h₁ h₂ ?_
  filter_upwards [h, select_legal hu, eventually_all.mpr h₃] with m hm hs he
  exact (hm _ hs).curve (fun i => (he i).1) (fun i => (he i).2) a b c

end Physical
end SynchronousBinary.Tsirelson.Threshold
