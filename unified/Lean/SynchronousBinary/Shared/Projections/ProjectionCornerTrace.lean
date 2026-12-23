import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! The normalized trace on the actual projection corner and the normalized
matrix trace formula. -/
noncomputable section
namespace SynchronousBinary.ProjectionCorner
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem normalized_corner_trace (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (L : A) (hL : IsStarProjection L) (n : ℕ) (hn : n≠0) (htL : τ L=1/(n:ℂ)) :
    ∃ σ : Corner L hL →ₗ[ℂ] ℂ,
      (∀ a, σ a=(n:ℂ)*τ (a:A)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) := by
  have hnC : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  let σ : Corner L hL →ₗ[ℂ] ℂ :=
    { toFun := fun a => (n:ℂ)*τ (a:A)
      map_add' := by intro a b; simp only [corner_coe_add,map_add,mul_add]
      map_smul' := by
        intro c a
        simp only [corner_coe_smul,map_smul,smul_eq_mul,RingHom.id_apply]
        ring }
  refine ⟨σ,fun _ => rfl,?_,?_,?_,?_⟩
  · change (n:ℂ)*τ L=1
    simp [htL,hnC]
  · intro a b
    change (n:ℂ)*τ ((a:A)*(b:A))=(n:ℂ)*τ ((b:A)*(a:A))
    rw [htr]
  · intro a
    change 0≤(n:ℂ)*τ (star (a:A)*(a:A))
    exact mul_nonneg (Nat.cast_nonneg _) (τ.map_nonneg (star_mul_self_nonneg _))
  · intro a ha
    apply Subtype.ext
    change (a:A)=0
    apply hf
    change (n:ℂ)*τ (star (a:A)*(a:A))=0 at ha
    exact (mul_eq_zero.mp ha).resolve_left hnC

theorem normalized_matrix_trace {I : Type*} [Fintype I]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (L : A) (hL : IsStarProjection L) (W : I → A) (hsum : (∑ i, W i*star (W i))=1)
    (Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j)
    (n : ℕ) (hn : n≠0) (σ : Corner L hL →ₗ[ℂ] ℂ)
    (hσ : ∀ a, σ a=(n:ℂ)*τ (a:A)) :
    ∀ a, τ a=1/(n:ℂ)*(∑ i, σ (Φ a i i)) := by
  classical
  intro a
  have hnC : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  calc
    τ a=∑ i, τ (star (W i)*a*W i) := MatrixFrame.trace_coordinates τ.toLinearMap.toAddMonoidHom htr W hsum a
    _=1/(n:ℂ)*(∑ i, σ (Φ a i i)) := by
      simp only [hσ,hΦ,←Finset.mul_sum]
      rw [one_div,←mul_assoc,inv_mul_cancel₀ hnC,one_mul]

end SynchronousBinary.ProjectionCorner
