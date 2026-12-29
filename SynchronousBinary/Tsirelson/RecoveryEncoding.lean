import SynchronousBinary.Tsirelson.RecoveryOverlap
import SynchronousBinary.Tsirelson.RecoverySpacing
import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! Equation (6.1) inside an actual C⋆-algebra with normalized trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace SynchronousBinary.Tsirelson.Recovery
open MatrixSpectral
open scoped ComplexOrder

variable {m : ℕ} [NeZero m] {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The projection and all coordinate projections have trace 1 / m². -/
theorem encoded_tuple_uniform (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1)
    (ht : ∀ a b, τ (a*b)=τ (b*a)) (T : Fin m → A)
    (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
      (ρ : B →ₚ[ℂ] ℂ) (G : B) (P : Index m → B),
      ρ 1 = 1 ∧ (∀ a b, ρ (a*b)=ρ (b*a)) ∧ IsStarProjection G ∧ 0 < (ρ G).re ∧
      (∀ u, IsStarProjection (P u)) ∧ (∑ u, P u) = 1 ∧ (∀ u v, u ≠ v → P u * P v = 0) ∧
      (ρ G = (Fintype.card (Index m) : ℂ)⁻¹) ∧ (∀ u, ρ (P u) = ρ G) ∧
      ∀ u v, (ρ (P u * G * P v * G)).re / (ρ G).re =
        copies (fun i j => (τ (T i * T j)).re) u v := by
  let B := CStarMatrix (Index m) (Index m) A
  let Φ : Matrix (Index m) (Index m) A ≃⋆ₐ[ℂ] B := CStarMatrix.ofMatrixStarAlgEquiv
  let U := representedTrace Φ τ
  have hU := representedTrace_properties Φ τ hn ht
  let n := Fintype.card (Index m)
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℂ := (((n : ℝ)⁻¹ : ℝ) : ℂ)
  have hc : 0 ≤ c := Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hnr).le, by simp [c]⟩
  let ρ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (c • U.toLinearMap) (by
    intro x hx
    exact mul_nonneg hc (U.map_nonneg hx))
  have hr (x : B) : ρ x = c * U x := rfl
  have hρ : ρ 1 = 1 := by
    change c * representedTrace Φ τ 1 = 1
    rw [hU.1]
    change c * (n : ℂ) = 1
    simp only [c, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hnc]
  have htr (x y : B) : ρ (x*y) = ρ (y*x) := congrArg (fun z => c * z) (hU.2 x y)
  let g := povmBlockProjection (repeatEffects T)
  let e : Index m → Matrix (Index m) (Index m) A := fun u => Matrix.single u u 1
  obtain ⟨_,_,hg,hgtr,hpair⟩ := repeat_projection τ hn ht T hp hs
  have hG : ρ (Φ g) = c := by
    rw [hr]
    unfold U
    rw [representedTrace_map, hgtr, mul_one]
  have hP (u : Index m) : IsStarProjection (e u) := by
    constructor
    · change e u * e u = e u
      simp only [e, Matrix.single_mul_single_same, one_mul]
    · change (e u).conjTranspose = e u
      simp only [e, Matrix.conjTranspose_single, star_one]
  refine ⟨B, inferInstance, inferInstance, inferInstance, ρ, Φ g, fun u => Φ (e u),
    hρ, htr, hg.map Φ.toStarAlgHom, ?_, fun u => (hP u).map Φ.toStarAlgHom,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG]
    exact inv_pos.mpr hnr
  · rw [← map_sum, show ∑ u, e u = 1 from coordinate_projection_sum, map_one]
  · intro u v huv
    rw [← map_mul, show e u * e v = 0 from Matrix.single_mul_single_of_ne _ _ _ _ huv _,
      map_zero]
  · rw [hG]
    simp only [c, n, Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro u
    rw [hG, hr]
    unfold U
    rw [representedTrace_map]
    simp [e, Matrix.single, hn, apply_ite]
  · intro u v
    rw [hG, ← map_mul, ← map_mul, ← map_mul, hr]
    unfold U
    rw [representedTrace_map, Complex.mul_re, show c.im = 0 from rfl, zero_mul,
      sub_zero, mul_div_cancel_left₀ _ (show c.re ≠ 0 from (inv_pos.mpr hnr).ne')]
    exact hpair u v

/-- The normalized corner pairing of the amplified spectral tuple recovers all
the original repeated POVM moments. -/
theorem encoded_tuple (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1)
    (ht : ∀ a b, τ (a*b)=τ (b*a)) (T : Fin m → A)
    (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
      (ρ : B →ₚ[ℂ] ℂ) (G : B) (P : Index m → B),
      ρ 1 = 1 ∧ (∀ a b, ρ (a*b)=ρ (b*a)) ∧ IsStarProjection G ∧ 0 < (ρ G).re ∧
      (∀ u, IsStarProjection (P u)) ∧ (∑ u, P u) = 1 ∧ (∀ u v, u ≠ v → P u * P v = 0) ∧
      ∀ u v, (ρ (P u * G * P v * G)).re / (ρ G).re =
        copies (fun i j => (τ (T i * T j)).re) u v := by
  obtain ⟨B,b,p,r,ρ,G,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,_,h₈⟩ :=
    encoded_tuple_uniform τ hn ht T hp hs
  exact ⟨B,b,p,r,ρ,G,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end SynchronousBinary.Tsirelson.Recovery
