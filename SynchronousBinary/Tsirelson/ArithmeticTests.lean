import SynchronousBinary.Tsirelson.ArithmeticIndependence
import SynchronousBinary.Tsirelson.ArithmeticChart

/-! The three specialization tests in Appendix A.3 as consequences of
linear independence of primitive-element coordinates. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial

theorem independent_real {J : Type*} [Fintype J] {v : J → ℝ}
    (h : LinearIndependent ℚ (fun j => (v j : ℂ))) : LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb
  apply Fintype.linearIndependent_iff.mp h b
  have hc := congrArg Complex.ofReal hb
  simpa only [Rat.smul_def,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast,
    Complex.ofReal_zero] using hc

def augmented {κ : Type*} (y : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some j => y j

variable {κ : Type*} [Fintype κ]

theorem no_relation {y : κ → ℝ} (h : LinearIndependent ℚ (augmented y))
    (m : κ → ℕ) (q : ℚ) (hm : (∑ j, (m j : ℝ) * y j) = q) : ∀ j, m j = 0 := by
  let b : Option κ → ℚ := fun i => Option.elim i (-q) fun j => m j
  have he : (∑ i, b i • augmented y i) = 0 := by
    rw [Fintype.sum_option]
    simp [b,augmented,Rat.smul_def,hm]
  intro j
  simpa [b] using Fintype.linearIndependent_iff.mp h b he (some j)

theorem full_test [Nonempty κ] {y : κ → ℝ} (h : LinearIndependent ℚ (augmented y)) :
    EqualMultiplicities y ∧ ¬ ∃ q : ℚ, (∑ j, y j) = q := by
  constructor
  · intro m q hm i j
    rw [no_relation h m q hm i,no_relation h m q hm j]
  rintro ⟨q,hq⟩
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact one_ne_zero (no_relation h (fun _ => 1) q (by simpa using hq) j)

theorem ratio_irrational {x : ℝ} (h : LinearIndependent ℚ ![(1 : ℝ), x]) :
    Irrational x := by
  rintro ⟨q,rfl⟩
  have he : ∑ i : Fin 2, ![-q, (1 : ℚ)] i • ![(1 : ℝ),(q : ℝ)] i = 0 := by
    simp [Fin.sum_univ_two,Rat.smul_def]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp h ![-q,1] he 1)

variable [DecidableEq κ]

/-- The constant occupies the slot vacated by the omitted unused gap. -/
def omitted (j : κ) (y : κ → ℝ) : κ → ℝ := fun i => if i = j then 1 else y i

theorem omitted_test {y : κ → ℝ} {j : κ} (h : LinearIndependent ℚ (omitted j y))
    {s : ℚ} (hs : (∑ i, y i) = s) : EqualMultiplicities y := by
  intro m q hm
  let b (i : κ) : ℚ := if i = j then (m j : ℚ) * s - q else (m i : ℚ) - m j
  have he (i : κ) : b i • omitted j y i =
      ((m i : ℝ) * y i - (m j : ℝ) * y i) +
        (if i = j then (m j : ℝ) * s - q else 0) := by
    by_cases hi : i = j
    · simp [b,omitted,hi,Rat.smul_def]
    simp [b,omitted,hi,Rat.smul_def,sub_mul]
  have hz : ∑ i, b i • omitted j y i = 0 := by
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,hm,hs]
    ring
  have hall (i : κ) : m i = m j := by
    by_cases hi : i = j
    · rw [hi]
    have ht := Fintype.linearIndependent_iff.mp h b hz i
    rw [show b i = (m i : ℚ) - m j by simp [b,hi]] at ht
    exact_mod_cast sub_eq_zero.mp ht
  intro i l
  rw [hall i,hall l]

theorem RationalLine.rational_value (F : RationalLine) (n : ℕ) :
    ∃ q : ℚ, F.value n = q := by
  refine ⟨((F.num.eval (n : ℤ) : ℤ) : ℚ) / ((F.den.eval (n : ℤ) : ℤ) : ℚ),?_⟩
  simp [RationalLine.value]

theorem omitted_test_of_sum {y : κ → ℝ} {j : κ} (h : LinearIndependent ℚ (omitted j y))
    {F : RationalLine} {n P : ℕ} (hp : 0 < P) (hs : (∑ i, y i) * P = F.value n) :
    EqualMultiplicities y := by
  obtain ⟨q,hq⟩ := F.rational_value n
  apply omitted_test h (s := q / P)
  rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff (by positivity : (P : ℝ) ≠ 0),hs,hq]

/-- The primitive element at n has the full expected degree. -/
def FullDegree (D : ℕ) (x : ℂ) : Prop :=
  ∃ p : ℚ[X], p.Monic ∧ Irreducible p ∧ p.natDegree = D ∧ aeval x p = 0

def RealPowerData {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ)
    (x : ℕ → ℂ) (v : ℕ → J → ℝ) : Prop :=
  PowerData D x (fun n j => (v n j : ℂ))

theorem RealPowerData.independent {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    {x : ℕ → ℂ} {v : ℕ → J → ℝ} (h : RealPowerData D x v) :
    ∀ᶠ n in atTop, FullDegree D (x n) → LinearIndependent ℚ (v n) := by
  filter_upwards [PowerData.independent h] with n hn
  rintro ⟨p,hp,hi,hd,hr⟩
  exact independent_real (hn p hp hi hd hr)

variable {D : ℕ} {x : ℕ → ℂ}

def RatioData (D : ℕ) (x : ℕ → ℂ) (α β : ℕ → ℝ) : Prop :=
  RealPowerData D x (fun n => ![(1 : ℝ),α n / β n]) ∨
    ∃ F : RationalLine, ∀ᶠ n in atTop, α n / β n = |F.value n|

theorem RatioData.test {α β : ℕ → ℝ} (h : RatioData D x α β) :
    ∃ r : Option RationalLine, ∀ᶠ n in atTop,
      FullDegree D (x n) → ratioTest r n (α n) (β n) := by
  rcases h with hp | ⟨F,hF⟩
  · exact ⟨none,hp.independent.mono fun _ hn hd => .inl (ratio_irrational (hn hd))⟩
  exact ⟨some F,hF.mono fun _ hn _ => .inr ⟨F,rfl,hn⟩⟩

def UnusedData (D : ℕ) (x : ℕ → ℂ) (P : ℕ → ℕ) (y : ℕ → κ → ℝ) : Prop :=
  RealPowerData D x (fun n => augmented (y n)) ∨
    ∃ (F : RationalLine) (j : κ), RealPowerData D x (fun n => omitted j (y n)) ∧
      ∀ᶠ n in atTop, (∑ i, y n i) * P n = F.value n

theorem UnusedData.test [Nonempty κ] {P : ℕ → ℕ} {y : ℕ → κ → ℝ}
    (h : UnusedData D x P y) :
    ∃ r : Option RationalLine, ∀ᶠ n in atTop, 0 < P n → FullDegree D (x n) →
      EqualMultiplicities (y n) ∧ sumTest r n (P n) (y n) := by
  rcases h with hp | ⟨F,j,hp,hF⟩
  · refine ⟨none,?_⟩
    filter_upwards [hp.independent] with n hn
    intro _ hd
    have hh := full_test (hn hd)
    exact ⟨hh.1,.inl hh.2⟩
  refine ⟨some F,?_⟩
  filter_upwards [hp.independent,hF] with n hn hs
  intro hP hd
  exact ⟨omitted_test_of_sum (hn hd) hP hs,.inr ⟨F,rfl,hs⟩⟩

end SynchronousBinary.Tsirelson.Word
