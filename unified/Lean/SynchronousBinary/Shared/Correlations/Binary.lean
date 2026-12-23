import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SynchronousBinary
variable {ι : Type*}

theorem moments_binaryTable (m : Moments ι) :
    tableMoments (binaryTable m) = m := rfl

theorem binaryTable_injective : Function.Injective (@binaryTable ι) := by
  intro m n h
  exact congrArg tableMoments h

theorem binaryTable_normalized (m : Moments ι) (i j : ι) :
    binaryTable m i j false false + binaryTable m i j false true +
      binaryTable m i j true false + binaryTable m i j true true = 1 := by
  simp only [binaryTable]
  ring

theorem binaryTable_synchronous (m : Moments ι) (i : ι) (a b : Bool)
    (h : a ≠ b) : binaryTable m i i a b = 0 := by
  cases a <;> cases b <;> simp_all [binaryTable]

theorem binaryTable_alice (m : Moments ι) (i j : ι) (a : Bool) :
    binaryTable m i j a false + binaryTable m i j a true =
      binaryTable m i i a false + binaryTable m i i a true := by
  cases a <;> simp only [binaryTable] <;> ring

theorem binaryTable_bob (m : Moments ι) (i j : ι) (b : Bool) :
    binaryTable m i j false b + binaryTable m i j true b =
      binaryTable m j j false b + binaryTable m j j true b := by
  cases b <;> simp only [binaryTable] <;> ring

theorem binaryTable_of_admissible (m : Moments ι) (hm : Admissible m) :
    SynchronousTable (binaryTable m) := by
  obtain ⟨hs, hn, hu, hl⟩ := hm
  refine ⟨?_, binaryTable_normalized m, binaryTable_synchronous m,
    binaryTable_alice m, binaryTable_bob m, ?_⟩
  · intro i j a b
    have h₁ := hn i j
    have h₂ := hu i j
    have h₃ := hu j i
    have h₄ := hl i j
    have h₅ := hs i j
    cases a <;> cases b <;> simp only [binaryTable] <;> linarith
  · intro i j a b
    have h := hs i j
    cases a <;> cases b <;> simp only [binaryTable] <;> linarith

/-- Reconstruction uses synchrony and both no-signalling marginals, rather
than assuming the desired four formulas as part of the definition. -/
theorem binaryTable_reconstruct (p : Table ι) (hp : SynchronousTable p) :
    binaryTable (tableMoments p) = p := by
  funext i j a b
  have hi := hp.synchronous i true false (by decide)
  have hj := hp.synchronous j false true (by decide)
  have ha := hp.alice i j true
  have hb := hp.bob i j true
  have hn := hp.normalized i j
  cases a <;> cases b <;> simp only [binaryTable, tableMoments] <;> linarith

theorem admissible_tableMoments (p : Table ι) (hp : SynchronousTable p) :
    Admissible (tableMoments p) := by
  have he := binaryTable_reconstruct p hp
  have hn : ∀ i j a b, 0 ≤ binaryTable (tableMoments p) i j a b := by
    simpa only [he] using hp.nonneg
  refine ⟨fun i j => hp.exchange i j true true, ?_, ?_, ?_⟩
  · intro i j
    exact hp.nonneg i j true true
  · intro i j
    have h := hn i j true false
    simpa only [binaryTable, sub_nonneg] using h
  · intro i j
    have h := hn i j false false
    simp only [binaryTable] at h
    linarith

theorem binaryTable_affine (m n : Moments ι) (t : ℝ) (i j : ι) (a b : Bool) :
    binaryTable (fun i j => t * m i j + (1-t) * n i j) i j a b =
      t * binaryTable m i j a b + (1-t) * binaryTable n i j a b := by
  cases a <;> cases b <;> simp only [binaryTable] <;> ring

theorem binaryTable_error (m n : Moments ι) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, |m i j - n i j| ≤ ε) (i j : ι) (a b : Bool) :
    |binaryTable m i j a b - binaryTable n i j a b| ≤ 3 * ε := by
  have h₁ := (abs_le.mp (h i i))
  have h₂ := (abs_le.mp (h j j))
  have h₃ := (abs_le.mp (h i j))
  cases a <;> cases b <;> simp only [binaryTable] <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem tableMoments_error (p q : Table ι) (ε : ℝ)
    (h : ∀ i j a b, |p i j a b - q i j a b| ≤ ε) (i j : ι) :
    |tableMoments p i j - tableMoments q i j| ≤ ε := h i j true true

end SynchronousBinary
