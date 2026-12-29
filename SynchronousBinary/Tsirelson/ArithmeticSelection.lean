import SynchronousBinary.Tsirelson.ArithmeticLine

/-! Arithmetic and limiting conclusions of Proposition 9.2 on a single
line. Here the unused gaps have their actual, unscaled costs. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

variable {κ : Type*} [Fintype κ]

/-- Normalize unused gaps by the threshold. -/
def scaledUnused (c : ℝ) (n : ℕ) (g : κ → ℝ) := fun j => g j / (n * c)

private theorem uniform_unused_bound {c : ℝ} (hc : 0 < c)
    {g : ℕ → κ → ℝ} {G : κ → ℝ} (hg : Tendsto g atTop (𝓝 G)) (hG : ∀ j, 0 < G j) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ j, L ≤ n * scaledUnused c n (g n) j := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ j, x < G j / c := by
    apply eventually_all.mpr
    intro j
    exact (eventually_lt_nhds (div_pos (hG j) hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨L,hL,hLg⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioi 0) hev).exists
  refine ⟨L,hL,eventually_all.mpr fun j => ?_⟩
  have ht := (tendsto_pi_nhds.mp hg j).div_const c
  filter_upwards [ht.eventually_const_le (hLg j), eventually_gt_atTop 0] with n hn hn'
  refine hn.trans_eq ?_
  unfold scaledUnused
  field_simp

private theorem coefficient_bound {q : ℕ → ℝ} {Q : ℝ}
    (hq : Tendsto (fun n : ℕ => q n / n) atTop (𝓝 Q)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, |q n| ≤ L * n := by
  refine ⟨|Q| + 1, by positivity, ?_⟩
  filter_upwards [hq.abs.eventually_le_const (lt_add_one |Q|), eventually_gt_atTop 0] with n hn hn'
  rw [abs_div, Nat.abs_cast] at hn
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp hn

theorem eventually_signed {q : ℕ → GapVector} {Q : GapVector} (hQ : signedGaps Q)
    (hq : ∀ i, Tendsto (fun n : ℕ => q n i / n) atTop (𝓝 (Q i))) :
    ∀ᶠ n in atTop, signedGaps (q n) := by
  filter_upwards [hQ.eventually (q := fun n i => q n i / n) hq,
    eventually_gt_atTop 0] with n hn hn'
  have hn'' : (0 : ℝ) < n := by positivity
  exact ⟨(div_pos_iff_of_pos_right hn'').mp hn.1,
    fun i hi hi' => by simpa only [zero_mul] using (div_lt_iff₀ hn'').mp (hn.2 i hi hi')⟩

/-- The arithmetic content of (i), together with (ii) and (iii). -/
structure Selected (k n : ℕ) (C H : ℝ) (p : LengthVector) (g : κ → ℝ) (q : GapVector) : Prop where
  threshold : 0 < H
  long : ∀ i, n ≤ p i
  coprime : Pairwise fun i j => Nat.Coprime (p i) (p j)
  distinct : Function.Injective p
  positive : ∀ j, 0 < g j
  powers : ∀ w : List (Fin 8 ⊕ κ), cost (Sum.elim (fun i => H / p i) g) w = H ↔
    ∃ i, w = List.replicate (p i) (.inl i)
  signs : signedGaps q
  first : GoodRatio k n C |q 0| |q 6|
  second : GoodRatio k n C |q 1| |q 5|

/-- All estimates are uniform on the line, independently of the progression
used for coprimality and the subsequence used for specialization. -/
theorem eventually_selected (s : LineTests) (a d : LengthVector)
    (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 < c)
    {g : ℕ → κ → ℝ} {G : κ → ℝ} (hg : Tendsto g atTop (𝓝 G)) (hG : ∀ j, 0 < G j)
    {q : ℕ → GapVector} {Q : GapVector} (hQ : signedGaps Q)
    (hq : ∀ i, Tendsto (fun n : ℕ => q n i / n) atTop (𝓝 (Q i))) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Pairwise fun i j => Nat.Coprime (lengths a d n i) (lengths a d n j)) →
      s.hold n (lengths a d n) (scaledUnused c n (g n)) (q n) →
      Selected k n C (n * c) (lengths a d n) (g n) (q n) := by
  classical
  obtain ⟨L, hL, hL'⟩ := uniform_unused_bound hc hg hG
  obtain ⟨L₁,hL₁,hL₁'⟩ := coefficient_bound (q := fun n => q n 6) (hq 6)
  obtain ⟨L₂,hL₂,hL₂'⟩ := coefficient_bound (q := fun n => q n 5) (hq 5)
  obtain ⟨k₁,C₁,hC₁,h₁⟩ := ratioTest.eventually_good s.first hL₁
  obtain ⟨k₂,C₂,hC₂,h₂⟩ := ratioTest.eventually_good s.second hL₂
  refine ⟨max k₁ k₂,max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hL', hL₁', hL₂', h₁, h₂, sumTest.eventually_pass (κ := κ) s.unused hL,
      eventually_signed hQ hq, eventually_gt_atTop 1] with n hy hβ hβ' hr hr' hu hs hn
  intro hp htest
  obtain ⟨heq,hf,hfirst,hsecond⟩ := htest
  have hn' : 0 < n := by omega
  have hH : 0 < n * c := by positivity
  have hl (i : Fin 8) : n ≤ lengths a d n i :=
    (Nat.le_mul_of_pos_right n (hd i)).trans (Nat.le_add_left _ _)
  have hpos (j : κ) : 0 < scaledUnused c n (g n) j :=
    pos_of_mul_pos_right (hL.trans_le (hy j)) (Nat.cast_nonneg n)
  have hn₆ := hs.2 6 (by decide) (by decide)
  have hn₅ := hs.2 5 (by decide) (by decide)
  have hn₁ := hs.2 1 (by decide) (by decide)
  refine ⟨hH,hl,hp,?_,?_,?_,hs,?_,?_⟩
  · intro i j he
    by_contra hij
    have h := (hp hij).gcd_eq_one
    rw [he, Nat.gcd_self] at h
    exact (hn.trans_le (hl j)).ne h.symm
  · exact fun j => (div_pos_iff_of_pos_right hH).mp (hpos j)
  · intro w
    have h := pure_with_unused (lengths a d n) _ (fun i => hn'.trans_le (hl i)) hp hpos heq
      (hu _ _ hy hf) hH w
    simpa only [scaledUnused, mul_div_cancel₀ _ hH.ne'] using h
  · exact (hr _ _ (abs_pos.mpr hs.1.ne') (abs_pos.mpr hn₆.ne) hβ hfirst).mono hn'
      (le_max_left _ _) (le_max_left _ _)
  · exact (hr' _ _ (abs_pos.mpr hn₁.ne) (abs_pos.mpr hn₅.ne) hβ' hsecond).mono hn'
      (le_max_right _ _) (le_max_right _ _)

end SynchronousBinary.Tsirelson.Word
