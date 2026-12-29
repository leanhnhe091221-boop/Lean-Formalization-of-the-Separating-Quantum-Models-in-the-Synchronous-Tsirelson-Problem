import SynchronousBinary.Tsirelson.ThresholdFiveCone

/-! §§11.2–11.3 with each tracial test restricted to a factor passing
all five-projection tests. The hypothesis on the directions is the output
of scalar-sum elimination, so no closure property of the factor is used. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Positions
open scoped Topology ComplexOrder
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Physical
def GoodFive (R : Table) : Prop := CoreTransferFive (C R) (t R)

lemma GoodFive.gauge {R S : Table} (h : GoodFive R) (r c : Fin 8 → ℝ)
    (he : ∀ i j, i ≠ j → R i j = S i j + r i + c j) : GoodFive S := by
  obtain ⟨hC, ht⟩ := Physical.gauge R S r c he
  intro n hn b ℓ X z hf h5
  obtain ⟨Y, hy, hu⟩ := h n hn b ℓ X z hf h5
  have e (i j : Fin 4) :
      (if i < j then C R i.castSucc j.castSucc else 0) =
      (if i < j then C S i.castSucc j.castSucc else 0) := by
    split
    · exact hC _ _ (Fin.castSucc_injective _ |>.ne (by omega))
    · rfl
  refine ⟨Y, hy, ?_⟩
  simpa only [core, e, ht] using hu

lemma GoodFive.scaled {R : Table} (h : GoodFive R) {a : ℝ} (ha : 0 < a) :
    GoodFive (fun i j => a * R i j) := by
  unfold GoodFive at *
  have hC : C (fun i j => a * R i j) = fun i j => a * C R i j := by
    funext i j; rw [C_expand, C_expand]; ring
  have ht : t (fun i j => a * R i j) = fun i => a * t R i := by
    funext i; rw [t_expand, t_expand]; ring
  rw [hC, ht]
  exact h.scaled ha

lemma GoodFive.limit {α : Type*} {l : Filter α} [l.NeBot] {F : α → Table} {R : Table}
    (h : ∀ᶠ x in l, GoodFive (F x)) (ht : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (R i j))) :
    GoodFive R := by
  have hh : Tendsto F l (𝓝 R) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (ht i))
  have hc (i j) : Continuous (fun T : Table => C T i j) := by
    simp only [C_expand]
    fun_prop
  have hz (i) : Continuous (fun T : Table => t T i) := by
    simp only [t_expand]
    fun_prop
  exact CoreTransferFive.limit (A := fun x => C (F x)) (s := fun x => t (F x))
    (fun i j => ((hc i j).tendsto R).comp hh) (fun i => ((hz i).tendsto R).comp hh) h

lemma GoodFive.variation (F : ℝ → Table) (R : Table) (r c v w : Fin 8 → ℝ)
    (h₀ : ∀ i j, i ≠ j → F 0 i j = r i + c j)
    (hd : ∀ i j, i ≠ j → HasDerivAt (fun z => F z i j) (R i j + v i + w j) 0)
    (ht : ∀ᶠ z in 𝓝[>] (0:ℝ), CoreTransferFive (C (F z)) (t (F z))) :
    GoodFive R := by
  let A (z : ℝ) : Table := fun i j => if i = j then 0 else z⁻¹ * (F z i j - F 0 i j)
  let T : Table := fun i j => if i = j then 0 else R i j + v i + w j
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), GoodFive (A z) := by
    filter_upwards [ht, self_mem_nhdsWithin] with z he hz
    change 0 < z at hz
    apply ((show GoodFive (F z) from he).scaled (inv_pos.mpr hz)).gauge (fun i => z⁻¹ * r i)
      (fun i => z⁻¹ * c i)
    intro i j hij
    rw [show A z i j = _ from if_neg hij, h₀ i j hij]
    ring
  have good : GoodFive T := by
    refine GoodFive.limit hh ?_
    intro i j
    by_cases hij : i = j
    · simp only [A, T, if_pos hij]
      exact tendsto_const_nhds
    · simpa only [T, A, if_neg hij, zero_add, smul_eq_mul] using
        (hd i j hij).tendsto_slope_zero_right
  exact good.gauge v w fun i j hij => if_neg hij

def DirectionsFive (a b h g : ℝ) (j : Fin 8 → ℕ) : Prop :=
  ∀ u v z : ℝ, ∃ (F : ℝ → Table) (r c s w : Fin 8 → ℝ),
    (∀ i k, i ≠ k → F 0 i k = r i + c k) ∧
    (∀ i k, i ≠ k → HasDerivAt (fun t => F t i k)
      (variation b h g u v z (first a b j) (second a b j) i k + s i + w k) 0) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), CoreTransferFive (C (F ε)) (t (F ε))

lemma DirectionsFive.all_forms {a b h g : ℝ} {j : Fin 8 → ℕ}
    (hd : DirectionsFive a b h g j) (hb : b ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0)
    (A B D : ℝ) : GoodFive (kernel A B D (first a b j) (second a b j)) := by
  obtain ⟨u, v, z, he⟩ := Word.all_bilinear_forms b h g A B D hb hh hg
  obtain ⟨F, r, c, s, w, h₀, h₁, h₂⟩ := hd u v z
  refine GoodFive.variation F _ r c s w h₀ ?_ h₂
  intro i k hik
  simpa only [variation, he, kernel, W] using h₁ i k hik

def NearbyFive (m : ℕ) (j : Fin 8 → ℕ) : Prop :=
  ∃ a b h g : ℕ → ℝ, Tendsto a atTop (𝓝 2) ∧ Tendsto b atTop (𝓝 (step m)) ∧
    ∀ k, b k ≠ 0 ∧ h k ≠ 0 ∧ g k ≠ 0 ∧ DirectionsFive (a k) (b k) (h k) (g k) j

/-- The physical input from §§9–10, with (10.9) only for the original
physical parameters. No parabolic or unconstrained transfer is assumed. -/
def PhysicalInputFive : Prop :=
  ∀ᶠ m in atTop, ∀ j, Legal (dim m) j → NearbyFive m j

lemma kernel_limit_five {α : Type*} {l : Filter α} [l.NeBot] {p q : α → Fin 8 → ℝ}
    {x y : Fin 8 → ℝ} (a b c : ℝ)
    (hx : ∀ i, Tendsto (fun m => p m i) l (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun m => q m i) l (𝓝 (y i)))
    (h : ∀ᶠ m in l, GoodFive (kernel a b c (p m) (q m))) :
    GoodFive (kernel a b c x y) := by
  apply GoodFive.limit h
  intro i j
  exact ((((hx i).const_mul a).mul (hx j)).add
    ((((hx i).mul (hy j)).add ((hy i).mul (hx j))).const_mul b)).add
    (((hy i).const_mul c).mul (hy j))

lemma NearbyFive.equal {m : ℕ} {j : Fin 8 → ℕ} (h : NearbyFive m j)
    (h₀ : ∀ i, Word.site 2 (step m) (j i) ≠ 0)
    (h₁ : ∀ i, step m - Word.site 2 (step m) (j i) ≠ 0) (A B D : ℝ) :
    GoodFive (kernel A B D (first 2 (step m) j) (second 2 (step m) j)) := by
  obtain ⟨a,b,h,g,ha,hb,hd⟩ := h
  have hs (i : Fin 8) :
      Tendsto (fun k => Word.site (a k) (b k) (j i)) atTop
        (𝓝 (Word.site 2 (step m) (j i))) := by
    unfold Word.site
    split_ifs
    · exact ha.sub (hb.const_mul _)
    · exact (hb.const_mul _).sub ha
  refine kernel_limit_five (l := atTop) (p := fun k => first (a k) (b k) j)
    (q := fun k => second (a k) (b k) j) _ _ _ ?_ ?_ ?_
  · intro i
    exact tendsto_const_nhds.div (hs i) (h₀ i)
  · intro i
    exact tendsto_const_nhds.div (hb.sub (hs i)) (h₁ i)
  exact Eventually.of_forall fun k =>
    (hd k).2.2.2.all_forms (hd k).1 (hd k).2.1 (hd k).2.2.1 A B D

lemma NearbyFive.curve {m : ℕ} {j : Fin 8 → ℕ} (h : NearbyFive m j)
    (h₀ : ∀ i, Word.site 2 (step m) (j i) ≠ 0)
    (h₁ : ∀ i, step m - Word.site 2 (step m) (j i) ≠ 0) (A B D : ℝ) :
    GoodFive (kernel A B D (first 2 (step m) j) (curved (step m) (first 2 (step m) j))) := by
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

theorem PhysicalInputFive.parabola (h : PhysicalInputFive) {u : Fin 8 → ℝ}
    (hz : u 0 = -1) (hp : ∀ i, i ≠ 0 → 1 ≤ u i) (a b c : ℝ) :
    GoodFive (parabolic a b c u) := by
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
  refine kernel_limit_five (p := p) (q := fun m => curved (step m) (p m)) a b c h₁ h₂ ?_
  filter_upwards [h, select_legal hu, eventually_all.mpr h₃] with m hm hs he
  exact (hm _ hs).curve (fun i => (he i).1) (fun i => (he i).2) a b c

open Finset
theorem PhysicalInputFive.translated (h : PhysicalInputFive) {x : Fin 8 → ℝ}
    (hz : x 0 = 0) (hp : ∀ i, i ≠ 0 → 0 < x i) (a b c : ℝ) :
    GoodFive (parabolic a b c x) := by
  let L := 1 + ∑ i, 2 / x i
  have hn (i : Fin 8) : 0 ≤ 2 / x i := by
    by_cases hi : i = 0
    · simp [hi, hz]
    exact div_nonneg (by norm_num) (hp i hi).le
  have hl : 0 < L := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hn i)
  let u := fun i => L * x i - 1
  have hu : u 0 = -1 := by simp [u, hz]
  have hp' (i : Fin 8) (hi : i ≠ 0) : 1 ≤ u i := by
    have hb : 2 / x i ≤ L := le_trans (single_le_sum (f := fun i => 2 / x i)
      (fun k _ => hn k) (mem_univ i)) (le_add_of_nonneg_left one_pos.le)
    unfold u
    linarith only [(div_le_iff₀ (hp i hi)).mp hb]
  let s := L⁻¹
  let A := a*s^2 + 4*b*s^3 + 4*c*s^4
  let B := b*s^3 + 2*c*s^4
  let D := c*s^4
  apply (h.parabola hu hp' A B D).gauge
    (fun i => Physical.parabola A B D (u i) (-1))
    (fun j => Physical.parabola A B D (-1) (u j) - Physical.parabola A B D (-1) (-1))
  intro i j _
  have e (k : Fin 8) : s * (u k + 1) = x k := by
    unfold s u
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  simpa only [e, parabolic, kernel, Physical.parabola, A, B, D] using shifted_form a b c s (u i) (u j)

end Physical

/-- Equation (11.1), for arbitrary entries A, B, D of a real symmetric
two-by-two matrix and six positive sites. -/
theorem proposition_11_2_five (phys : Physical.PhysicalInputFive) {n : ℕ} (hn : 1 ≤ n)
    (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a c L : ℝ)
    (hC : ∀ i j, C i j = Physical.parabola A B D (x i) (x j) - Physical.parabola A B D g d)
    (hp : Physical.parabola A B D (x 0) d - Physical.parabola A B D g d = -a)
    (hc : Physical.parabola A B D (x 1) d - Physical.parabola A B D g d - 2*(-a) = c)
    (ha : 0 < a) (hy : Monotone (grid (n := n) a (b 0) L c)) :
    SpectralTransferFive n C b a (grid a (b 0) L c) := by
  let R := Physical.parabolic A B D (Physical.coordinates x g d)
  have hT : Physical.GoodFive R :=
    phys.translated rfl (Physical.coordinates_positive hx hg hd) A B D
  obtain ⟨eC, et⟩ := Physical.parameters A B D x g d
  have he : Positions.cutBlock (Physical.C R) = C :=
    funext fun i => funext fun j => (eC i j).trans (hC i j).symm
  have ht₀ : Physical.t R 0 = -a := (et 0).trans hp
  have ht₁ : Physical.t R 1 - 2 * Physical.t R 0 = c := by
    rw [ht₀]
    exact (congrArg (fun z => z - 2*(-a)) (et 1)).trans hc
  have hgrid : Monotone (grid (n := n) a (b 0) L (Physical.t R 1 - 2 * Physical.t R 0)) :=
    ht₁.symm ▸ hy
  have h := Positions.spectral_of_core_five (Physical.C R) (Physical.t R) b hT hn ha ht₀ L hgrid
  rwa [he, ht₁] at h

theorem spectral_realized_five (phys : Physical.PhysicalInputFive)
    (α w : ℝ) (n : ℕ) (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a c L ε : ℝ)
    (hn : 1 ≤ n) (ha : 0 < a) (h : realizes α w ε a c C)
    (hy : Monotone (grid (n := n) a (b 0) L c)) :
    SpectralTransferFive n C b a (grid a (b 0) L c) := by
  obtain ⟨x, g, d, hx, hg, hd, hC, hp, hc⟩ := h
  have he (u v : ℝ) : Physical.parabola (ε*(α+w^2)) (ε*(-w)) ε u v = form ε α w u v := by
    unfold Physical.parabola Physical.W form
    ring
  refine proposition_11_2_five phys hn (ε*(α+w^2)) (ε*(-w)) ε x g d hx hg hd C b a c L
    ?_ ?_ ?_ ha hy
  · simpa only [he] using hC
  · simpa only [he] using hp
  · simpa only [he] using hc

/-- Equation (11.5) with the actual normal tracial source and a matrix tracial
ultraproduct target. The coefficients have the expansion in
`coeff_epsilon_expansion` and their values at zero satisfy `coeff_fixed`. -/
theorem lemma_11_3_five (phys : Physical.PhysicalInputFive) (α : ℝ) {r : Fin 4 → ℝ}
    (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1)
    {κ β U : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hb' : β ≤ 1/32) (hu : 2 ≤ U) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransferFive ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1))
          (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) :=
  curved_transfer α hp hr hk hb hb' hu μ SpectralTransferFive
    (spectral_realized_five phys α (r 0 + r 1))

end SynchronousBinary.Tsirelson.Threshold
