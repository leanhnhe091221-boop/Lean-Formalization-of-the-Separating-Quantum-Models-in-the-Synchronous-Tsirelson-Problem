import SynchronousBinary.Tsirelson.CentralCutScore

/-! Amplification tests pass from a faithful tracial state to all
tracial states on the same von Neumann algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder CStarAlgebra
open Amplify
namespace CentralCut
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
variable {m k : ℕ}

omit [StarRing A] in
/-- Expand a separating hyperplane into an element of the original algebra. -/
theorem exists_score (P : Fin m → Block k A) (f : Moments (Fin m) →L[ℝ] ℝ) (r : ℝ) :
    ∃ x : A, ∀ L : A →ₗ[ℂ] ℂ, L 1 = 1 →
      (L x).re = f (fun i j => ((∑ l, L ((P i * P j) l l)) / k).re) - r := by
  let E (i j : Fin m) : Moments (Fin m) := Pi.single i (Pi.single j 1)
  let X := ∑ i, ∑ j, ((f (E i j) / k : ℝ) : ℂ) • (P i * P j).trace
  refine ⟨X - (r : ℂ) • (1 : A), fun L hL => ?_⟩
  let T : Moments (Fin m) := fun i j => ((∑ l, L ((P i * P j) l l)) / k).re
  have he : T = ∑ i, ∑ j, T i j • E i j := by
    ext i j
    simp only [E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [ite_apply,Pi.single_apply,mul_ite]
  change _ = f T - r
  rw [map_sub, map_smul, hL, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, he]
  congr 1
  simp only [X,Matrix.trace,Matrix.diag,map_sum,map_smul,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,T, Complex.div_natCast_re]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A failed test is detected by a single element, uniformly against
all normalized linear functionals passing the test. -/
theorem failure (σ : A →ₗ[ℂ] ℂ) (hs : σ 1 = 1) (hn : ¬ AmplificationTest σ m) :
    ∃ x : A, 0 < (σ x).re ∧
      ∀ L : A →ₗ[ℂ] ℂ, L 1 = 1 → AmplificationTest L m → (L x).re ≤ 0 := by
  unfold AmplificationTest at hn
  push Not at hn
  obtain ⟨k, hk, P, hp, hbad⟩ := hn
  obtain ⟨f, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    matrixApproximable_convex matrixApproximable_isClosed hbad
  obtain ⟨x, hx⟩ := exists_score P f r
  refine ⟨x, ?_, ?_⟩
  · rw [hx σ hs]
    exact sub_pos.mpr hr
  · intro L hl ha
    rw [hx L hl]
    exact sub_nonpos.mpr (hsep _ (ha k hk P hp)).le

end CentralCut

open CentralCut
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
local notation "A" => M.toStarSubalgebra

/-- Testing one faithful normalized trace suffices to control every
tracial state on a von Neumann algebra. -/
theorem AmplificationTest.change_trace (τ σ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1) (hs : σ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0) {m : ℕ}
    (ha : AmplificationTest τ m) : AmplificationTest σ m := by
  by_contra hn
  obtain ⟨x, hx, hb⟩ := failure σ.toLinearMap hs (m:=m) hn
  refine hx.not_ge (score_comparison M τ σ ht hs htr hσ hf x ?_)
  intro Z hz hc hnZ
  obtain ⟨hw, he⟩ := cut_positive M τ hf Z hz hnZ
  let w := (τ Z).re
  let L : A →ₗ[ℂ] ℂ := ((w:ℂ)⁻¹) • (τ.toLinearMap.comp (LinearMap.mul ℂ A Z))
  have hL (a : A) : L a = τ (Z*a) / (w : ℂ) := by
    change (w:ℂ)⁻¹ * τ (Z*a) = _
    rw [div_eq_mul_inv, mul_comm]
  have h1 : L 1 = 1 := by
    rw [hL, mul_one, he]
    exact div_self (by positivity)
  have htL : AmplificationTest L m := by
    rw [show ⇑L = _ from funext hL]
    exact AmplificationTest.central_cut τ.toLinearMap ht ha Z hz hc hw he
  have h := hb L h1 htL
  rw [hL, Complex.div_ofReal_re] at h
  simpa only [zero_mul] using (div_le_iff₀ hw).mp h

end SynchronousBinary.Tsirelson
