import SynchronousBinary.Tsirelson.ArithmeticDirection
import SynchronousBinary.Tsirelson.ArithmeticSpecialization
import SynchronousBinary.Tsirelson.WordDiagonal

/-! Coordinates on a local inverse branch in Appendix A.3.
The eight positive labels are 0 through 5, diamond (6), and star (7). -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

abbrev GapVector := Fin 8 → ℝ
abbrev LengthVector := Fin 8 → ℕ
abbrev GapArray := Fin 8 → Fin 8 → ℝ

def signedGaps (q : GapVector) : Prop :=
  0 < q 0 ∧ ∀ i, i ≠ 0 → i ≠ 7 → q i < 0

/-- Strict signs at the diagonal field and therefore on a sufficiently small chart. -/
theorem diagonal_signed (a b : ℝ) (j : Fin 8 → ℕ) (ha : a ≤ 3)
    (hlo : ∀ i, -a ≤ site a b (j i)) (hhi : ∀ i, site a b (j i) < a)
    (hodd : j 0 % 2 ≠ 0) (heven : ∀ i, i ≠ 0 → j i % 2 = 0) :
    let q (i : Fin 8) := (∑ k ∈ Finset.range (j i), edge a b 100 k) / diagonalGap a b 100 (j i)
    signedGaps (fun i => q i + q 7) := by
  have h (i : Fin 8) := diagonal_signs a b (j i) ha (hlo i) (hhi i)
  have h₀ := h 0
  have h₇ := h 7
  dsimp only at h₀ h₇ ⊢
  rw [if_neg hodd] at h₀
  rw [if_pos (heven 7 (by decide))] at h₇
  constructor
  · linarith
  intro i hi _
  have hi' := h i
  dsimp only at hi'
  rw [if_pos (heven i hi)] at hi'
  exact add_neg hi'.2 h₇.2

theorem signedGaps.eventually {ι : Type*} {f : Filter ι}
    {q : ι → GapVector} {Q : GapVector}
    (hs : signedGaps Q) (hq : ∀ i, Tendsto (fun n => q n i) f (𝓝 (Q i))) :
    ∀ᶠ n in f, signedGaps (q n) := by
  apply Filter.Eventually.and ((hq 0).eventually_const_lt hs.1)
  apply eventually_all.mpr
  intro i
  by_cases hi : i ≠ 0 ∧ i ≠ 7
  · exact ((hq i).eventually_lt_const (hs.2 i hi.1 hi.2)).mono (fun _ h _ _ => h)
  exact Eventually.of_forall fun _ h₁ h₂ => (hi ⟨h₁,h₂⟩).elim

def lengths (a d : LengthVector) (n : ℕ) : LengthVector := fun i => a i + n * d i
def lineGaps (a d : LengthVector) (c : ℝ) (n : ℕ) : GapVector :=
  fun i => (n : ℝ) * c / lengths a d n i
def limitGaps (d : LengthVector) (c : ℝ) : GapVector := fun i => c / d i

theorem tendsto_lineGaps (a d : LengthVector) (hd : ∀ i, 0 < d i) (c : ℝ) :
    Tendsto (lineGaps a d c) atTop (𝓝 (limitGaps d c)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_gap (a i) (d i) (hd i) c

/-- Equation (9.13). -/
def squareCoefficients (p : LengthVector) (M R : GapArray) : GapVector :=
  fun i => p i * M i i + p 7 * M 7 7 - 2 * M i 7 - 2 * R i 7

def limitingCoefficients (z : GapVector) (M : GapArray) : GapVector :=
  fun i => M i i / z i + M 7 7 / z 7

/-- Limit of the coefficients divided by n along a fixed line. -/
theorem tendsto_squareCoefficients (a d : LengthVector) (hd : ∀ i, 0 < d i)
    {c : ℝ} (hc : 0 < c) {M R : ℕ → GapArray} {m r : GapArray}
    (hM : Tendsto M atTop (𝓝 m)) (hR : Tendsto R atTop (𝓝 r)) (i : Fin 8) :
    Tendsto (fun n : ℕ => squareCoefficients (lengths a d n) (M n) (R n) i / n)
      atTop (𝓝 (c * limitingCoefficients (limitGaps d c) m i)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp (j : Fin 8) : Tendsto (fun n : ℕ => (lengths a d n j : ℝ) / n)
      atTop (𝓝 (d j : ℝ)) := by
    have hh := ((tendsto_const_nhds (x := (a j : ℝ))).div_atTop ht).add
      (tendsto_const_nhds (x := (d j : ℝ)))
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [lengths, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hm (i j : Fin 8) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j
  have hr (i j : Fin 8) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) j
  have h := (((hp i).mul (hm i i)).add ((hp 7).mul (hm 7 7))).sub
    (((tendsto_const_nhds (x := (2 : ℝ))).mul (hm i 7)).div_atTop ht)
  have h' := h.sub (((tendsto_const_nhds (x := (2 : ℝ))).mul (hr i 7)).div_atTop ht)
  have he : c * limitingCoefficients (limitGaps d c) m i =
      (d i : ℝ) * m i i + (d 7 : ℝ) * m 7 7 := by
    have hi := hd i
    have hs := hd 7
    unfold limitingCoefficients limitGaps
    field_simp
  rw [sub_zero, sub_zero, ← he] at h'
  apply h'.congr'
  filter_upwards with n
  simp only [squareCoefficients]
  ring

/-- A fixed optional rational-function presentation for each test.
None means that the specialization must be irrational. -/
structure LineTests where
  unused : Option RationalLine
  first : Option RationalLine
  second : Option RationalLine

def ratioTest (r : Option RationalLine) (n : ℕ) (α β : ℝ) : Prop :=
  Irrational (α / β) ∨ ∃ F, r = some F ∧ α / β = |F.value n|

def sumTest {κ : Type*} [Fintype κ] (r : Option RationalLine) (n P : ℕ) (y : κ → ℝ) : Prop :=
  (¬ ∃ q : ℚ, (∑ j, y j) = q) ∨ ∃ F, r = some F ∧ (∑ j, y j) * P = F.value n

def LineTests.hold {κ : Type*} [Fintype κ] (s : LineTests)
    (n : ℕ) (p : LengthVector) (y : κ → ℝ) (q : GapVector) : Prop :=
  EqualMultiplicities y ∧ sumTest s.unused n (∏ i, p i) y ∧
    ratioTest s.first n |q 0| |q 6| ∧ ratioTest s.second n |q 1| |q 5|

theorem ratioTest.eventually_good (r : Option RationalLine) {L : ℝ} (hL : 0 < L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ α β : ℝ, 0 < α → 0 < β → β ≤ L * n →
        ratioTest r n α β → GoodRatio k n C α β := by
  cases r with
  | none =>
    refine ⟨0,1,one_pos, Eventually.of_forall fun n α β _ _ _ h => .inl ?_⟩
    simpa [ratioTest] using h
  | some F =>
    obtain ⟨k,C,hC,he⟩ := F.good_ratio hL
    refine ⟨k,C,hC,he.mono fun n hn α β ha hb hl h => hn α β ha hb hl ?_⟩
    simpa [ratioTest] using h

theorem sumTest.eventually_pass {κ : Type*} [Fintype κ]
    (r : Option RationalLine) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℕ) (y : κ → ℝ), (∀ j, L ≤ (n : ℝ) * y j) →
      sumTest r n P y → DenominatorTest P y := by
  cases r with
  | none =>
    refine Eventually.of_forall fun n P y _ h => .inl ?_
    simpa [sumTest] using h
  | some F =>
    filter_upwards [F.unused_denominator (κ := κ) hL] with n hn
    intro P y hy h
    apply hn P y hy
    simpa [sumTest] using h

end SynchronousBinary.Tsirelson.Word
