import SynchronousBinary.Tsirelson.ThresholdProduct
import SynchronousBinary.Tsirelson.ThresholdVariance
import SynchronousBinary.TracialGNSPositiveNormality
import SynchronousBinary.NormalTracialMomentDefinitions

/-! Passing to the tracial GNS quotient gives the exact operator identity of Lemma 11.1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Matrix
open scoped ComplexOrder

open Filter
open scoped Topology

/-- Extension into a finite von Neumann algebra with faithful normal trace. -/
structure Extension (D : Model) where
  Hilbert : Type
  [normed : NormedAddCommGroup Hilbert]
  [inner : InnerProductSpace ℂ Hilbert]
  [complete : CompleteSpace Hilbert]
  algebra : VonNeumannAlgebra Hilbert
  trace : algebra.toStarSubalgebra →ₚ[ℂ] ℂ
  normalized : trace 1=1
  cyclic : ∀ a b, trace (a*b)=trace (b*a)
  faithful : ∀ a, trace (star a*a)=0 → a=0
  normal : VonNeumannProjection.NormalOnPositive algebra trace
  finite : ∀ V : algebra.toStarSubalgebra, star V*V=1 → V*star V=1
  π : D.A →⋆ₐ[ℂ] algebra.toStarSubalgebra
  pres : ∀ x, trace (π x) = D.tr x
  inj : Function.Injective π

attribute [instance] Extension.normed Extension.inner Extension.complete

namespace Extension
variable {D : Model} (E : Extension D)
abbrev A := E.algebra.toStarSubalgebra

def realize {I : Type} (P : I → E.A) (hp : ∀ i, IsStarProjection (P i)) :
    NormalTracialRealization (fun i j => (E.trace (P i * P j)).re) where
  Hilbert := E.Hilbert
  algebra := E.algebra
  trace := E.trace
  normalized := E.normalized
  cyclic := E.cyclic
  faithful := E.faithful
  normal := E.normal
  finite := E.finite
  projections := P
  isProjection := hp
  moments _ _ := rfl

end Extension

abbrev FillIdx (L : ℕ) := Fin L × Fin 4

def Fills (D : Model) (x : D.A) (L : ℕ) : Prop :=
  ∃ (E : Extension D) (Q : FillIdx L → E.A), (∀ j, IsStarProjection (Q j)) ∧
    (∀ j, E.trace (Q j) = 1/2) ∧ ∑ j, (Q j - (1/2:ℂ) • 1) = E.π x

theorem fills_of_null {D B : Model} {x : D.A} {L : ℕ}
    (hf : ∀ a, D.tr (star a * a) = 0 → a = 0)
    (φ : D.A →⋆ₐ[ℂ] B.A) (hp : ∀ a, B.tr (φ a) = D.tr a)
    (P : FillIdx L → B.A) (hP : ∀ j, IsStarProjection (P j))
    (ht : ∀ j, B.tr (P j) = 1/2)
    (hn : let y := φ x - ∑ j, (P j - (1/2:ℂ) • 1)
          B.tr (star y * y) = 0) : Fills D x L := by
  obtain ⟨M, ν, π, h₁, h₂, h₃, h₄, _, h₅, h₆, _⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension B.tr B.cyclic
  have hpres (a : D.A) : ν (π (φ a)) = D.tr a := (h₆ _).trans (hp _)
  have hi : Function.Injective (π.comp φ) := by
    intro a b he
    have hn : π (φ (a-b)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact he
    apply sub_eq_zero.mp
    apply hf
    rw [← hpres, map_mul, map_mul, hn, mul_zero, map_zero]
  let E : Extension D := {
    Hilbert := B.tr.GNS
    algebra := M
    trace := ν
    normalized := h₁.trans B.unit
    cyclic := h₂
    faithful := h₃
    normal := h₄
    finite := h₅
    π := π.comp φ
    pres := hpres
    inj := hi }
  refine ⟨E, fun j => π (P j), fun j => (hP j).map π, fun j => (h₆ _).trans (ht j), ?_⟩
  let y := φ x - ∑ j, (P j - (1/2:ℂ) • 1)
  have hy : π y = 0 := by
    apply h₃
    rw [← map_star, ← map_mul, h₆]
    exact hn
  simp only [y, map_sub, map_sum, map_smul, map_one, sub_eq_zero] at hy
  exact hy.symm

theorem fills_of_sequence {D : Model} {x : D.A} {L : ℕ}
    (hf : ∀ a, D.tr (star a * a) = 0 → a = 0)
    (B : ℕ → Model) (φ : ∀ n, D.A →⋆ₐ[ℂ] (B n).A)
    (hp : ∀ n a, (B n).tr (φ n a) = D.tr a)
    (P : ∀ n, FillIdx L → (B n).A) (hP : ∀ n j, IsStarProjection (P n j))
    (ht : ∀ n j, (B n).tr (P n j) = 1/2)
    (he : Tendsto (fun n => ‖(B n).tr.toPreGNS
      (φ n x - ∑ j, (P n j - (1/2:ℂ) • 1))‖) atTop (𝓝 0)) :
    Fills D x L := by
  let ψ := Bundle.lift φ
  let Q (j : FillIdx L) := Bundle.proj (fun n => P n j) (fun n => hP n j)
  refine fills_of_null (B := Bundle.joint B) hf ψ (Bundle.lift_trace φ hp) Q
    (fun j => Bundle.proj_isProj _ _) (fun j => Bundle.proj_trace _ _ (fun n => ht n j)) ?_
  apply Bundle.gram_zero
  simp only [map_sub, map_sum]
  exact he

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : VonNeumannAlgebra H} (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
  (hu : τ 1 = 1) (hc : ∀ a b, τ (a*b) = τ (b*a))

def asModel : Model where
  A := N.toStarSubalgebra
  tr := τ
  unit := hu
  cyclic := hc

/-- Lemma 11.1. A uniform choice of 4L projections for the whole operator norm ball.
The input need not be diffuse, factorial, or separable. -/
theorem tracial_filler {R : ℝ} (L : ℕ) (hL : 0 < L) (hR : 6*R ≤ L)
    (hf : ∀ a, τ (star a * a) = 0 → a = 0)
    {x : N.toStarSubalgebra} (hx : IsSelfAdjoint x) (hb : ‖x‖ ≤ R) (hz : τ x = 0) :
    Fills (asModel τ hu hc) x L := by
  let D := asModel τ hu hc
  choose s hl he using bounded_atoms N hx hb
  let C (n : ℕ) := Copies.build D (s n) (n+1)
  let B (n : ℕ) := (C n).B.amp (Copies.Idx (n+1))
  choose Q hQ ht hn using fun n => (C n).approximate L hL (hl n)
    (by linarith : 2 * (3*R) ≤ L) (a := x) hz
  refine fills_of_sequence hf B (fun n => (C n).into) (fun n => (C n).into_tr)
    Q hQ ht ?_
  let v := (τ (star x * x)).re
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => 2 * (2*R / ((n:ℝ)+1)) +
      Real.sqrt (((n:ℝ)+1)⁻¹ * v)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using
      (((h0.const_mul (2*R)).const_mul 2).add ((h0.mul_const v).sqrt))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hn n).trans ?_) h1
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (he n) (by norm_num)) le_rfl

theorem lemma_11_1 (R : ℝ) (_hR : 0 < R) :
    ∃ L : ℕ, 0 < L ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (M : VonNeumannAlgebra K) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (h₁ : ν 1 = 1) (h₂ : ∀ a b, ν (a*b) = ν (b*a)),
      (∀ a, ν (star a * a) = 0 → a = 0) → ∀ a : M.toStarSubalgebra,
      IsSelfAdjoint a → ‖a‖ ≤ R → ν a = 0 → Fills (asModel ν h₁ h₂) a L := by
  obtain ⟨L, hL⟩ := exists_nat_gt (6*R)
  refine ⟨L+1, Nat.succ_pos _, ?_⟩
  intro K _ _ _ M ν h₁ h₂ hf a ha hb hz
  exact tracial_filler ν h₁ h₂ _ (Nat.succ_pos _) (by push_cast; linarith) hf ha hb hz

end SynchronousBinary.Tsirelson.Threshold
