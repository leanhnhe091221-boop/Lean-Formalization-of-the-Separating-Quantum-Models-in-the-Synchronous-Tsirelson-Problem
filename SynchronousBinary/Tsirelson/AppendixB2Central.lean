import SynchronousBinary.Tsirelson.AppendixB2Expansion
import SynchronousBinary.Tsirelson.AppendixB2Identification
import SynchronousBinary.Tsirelson.AppendixB2Entry01
import SynchronousBinary.Tsirelson.AppendixB2Entry02
import SynchronousBinary.Tsirelson.AppendixB2Entry03
import SynchronousBinary.Tsirelson.AppendixB2Entry12
import SynchronousBinary.Tsirelson.AppendixB2Entry13
import SynchronousBinary.Tsirelson.AppendixB2Entry23
import SynchronousBinary.Tsirelson.AppendixBSpectrum

/-! Appendix B.2. All six coefficients from (15.2) and their transfer to the
root and sign tests of Appendix B.3. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def trialAt : Fin 4 → List ℤ := ![trial0, trial1, trial2, trial3]

def pairIndex : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def centralCoeffs (u : Fin 4 → ℤ → ℝ) (i : Fin 6) : ℝ :=
  centralForm (u (pairIndex i).1) (u (pairIndex i).2)

/-- Exactly the unit norm and distance estimates needed from B.1. -/
def TrialClose (u : Fin 4 → ℤ → ℝ) : Prop :=
  ∀ a, HasSum (fun i => u a i ^ 2) 1 ∧
    Summable (fun i => (u a i - trialVec (trialAt a) i)^2) ∧
    (∑' i, (u a i - trialVec (trialAt a) i)^2) ≤ (10:ℝ)⁻¹^50

theorem trialAt_valid (a : Fin 4) :
    (trialAt a).length = 96 ∧ 0 < normSq (trialAt a) := by
  have h := residual_certificates
  fin_cases a
  · exact ⟨h.1.1, h.1.2.1⟩
  · exact ⟨h.2.1.1, h.2.1.2.1⟩
  · exact ⟨h.2.2.1.1, h.2.2.1.2.1⟩
  · exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem TrialClose.near {u : Fin 4 → ℤ → ℝ} (h : TrialClose u) (a : Fin 4) :
    Near (u a) (trialVec (trialAt a)) 1 ((10:ℝ)⁻¹^25) := by
  obtain ⟨hl,hn⟩ := trialAt_valid a
  obtain ⟨hu,hs,he⟩ := h a
  exact near_of_squares (by positivity) hu (trial_norm hl hn) hs
    (by rw [← pow_mul]; exact he)

private theorem finite_entry {v w : List ℤ} {m : ℤ} (h : IntEnclosure v w m)
    (hl : v.length = 96 ∧ 0 < normSq v) (hk : w.length = 96 ∧ 0 < normSq w) :
    |centralForm (trialVec v) (trialVec w) * scale - ((m * 10^9 : ℤ) : ℝ)| < 10^9 := by
  have hb := h.bound hl.1 hl.2 hk.1 hk.2
  rw [abs_lt] at hb ⊢
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, scale, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith only [hb]

/-- Direct interval check of the upper triangle for the four normalized
integer vectors. The actual error is strictly less than 10⁻²³. -/
theorem finite_central_box (i : Fin 6) :
    |centralCoeffs (fun a => trialVec (trialAt a)) i * scale - centralMid i| < 10^9 := by
  fin_cases i
  · exact finite_entry entry01 (trialAt_valid 0) (trialAt_valid 1)
  · exact finite_entry entry02 (trialAt_valid 0) (trialAt_valid 2)
  · exact finite_entry entry03 (trialAt_valid 0) (trialAt_valid 3)
  · exact finite_entry entry12 (trialAt_valid 1) (trialAt_valid 2)
  · exact finite_entry entry13 (trialAt_valid 1) (trialAt_valid 3)
  · exact finite_entry entry23 (trialAt_valid 2) (trialAt_valid 3)

/-- Transfer of the trial calculation to the four infinite central vectors. -/
theorem central_box {u : Fin 4 → ℤ → ℝ} (hu : TrialClose u) (i : Fin 6) :
    |centralCoeffs u i * scale - centralMid i| ≤ (centralRadius : ℝ) := by
  have he : |centralCoeffs u i - centralCoeffs (fun a => trialVec (trialAt a)) i| ≤
      38 * ((10:ℝ)⁻¹^25) :=
    centralForm_lipschitz (hu.near (pairIndex i).1) (hu.near (pairIndex i).2)
  have hc := finite_central_box i
  rw [abs_lt] at hc
  rw [abs_le] at he ⊢
  rw [scale, Nat.cast_pow, Nat.cast_ofNat] at hc ⊢
  rw [centralRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  constructor <;> linarith only [he, hc]

/-- No root, sign or input-box assumptions beyond the four B.1 vector estimates. -/
theorem central_sign_test {u : Fin 4 → ℤ → ℝ} (hu : TrialClose u) :
    ∃ r : Inputs, r.c = centralCoeffs u ∧ StrictMono r.t ∧
      (realK r).charpoly.roots = Finset.univ.val.map r.t ∧
      (realK r).charpoly.roots.Nodup ∧
      ∀ i, (mixed i).eval r < -(67 / 1000) ∧
        |-(mixed i).eval r - (printedMid i : ℝ) / scale| < 1 / 10^6 :=
  finite_sign_test _ (central_box hu)

end SynchronousBinary.Tsirelson.AppendixB
