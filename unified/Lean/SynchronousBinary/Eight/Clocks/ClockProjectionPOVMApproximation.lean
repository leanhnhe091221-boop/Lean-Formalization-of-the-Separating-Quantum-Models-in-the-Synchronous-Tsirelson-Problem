import SynchronousBinary.Shared.Projections.EmbeddedProjectionPOVMApproximation
import SynchronousBinary.Matrix.Projections.MatrixIsometryCornerHom
import SynchronousBinary.Eight.Clocks.ClockPartitionCoordinateTrace

/-! The same isometric clock columns used by rigidity transfer coefficient
projection block moments into a corner of the matrix ultraproduct. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter Matrix
open scoped ComplexOrder

theorem matrixQuotient_clock_projection_blocks_approximable {A B I J : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : B →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] B)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (σ : A →ₚ[ℂ] ℂ) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (Φ : B ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) A) (d : ℝ) (hdne : d≠0)
    (hΦ : ∀ a, (∑ i, σ (Φ a i i))=(d:ℂ)*τ a)
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (G : Matrix J J A) (hG : IsStarProjection G) (hGt : (∑ i, σ (G i i))=1) :
    MatrixPOVMApproximable (fun i j => (σ (star (G i j)*G i j)).re) := by
  let ψ := Φ.symm.toNonUnitalStarAlgHom.comp (ClockPartition.compressionHom (A := A) p hp x hx hx1)
  have hψ (X : Matrix J J A) : τ (ψ X)=((d⁻¹:ℝ):ℂ)*(∑ i, σ (X i i)) := by
    have h := hΦ (ψ X)
    change (∑ i, σ (Φ (Φ.symm (ClockPartition.compression p x X)) i i))=(d:ℂ)*τ (ψ X) at h
    rw [Φ.apply_symm_apply,ClockPartition.compression_trace p hp x hx hx1 σ hσtr] at h
    rw [Complex.ofReal_inv,h,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hdne)]
  exact matrixQuotient_embedded_projection_blocks_approximable dims hd U hU τ F hF σ hσtr
    ψ d⁻¹ (inv_ne_zero hdne) hψ G hG hGt

end SynchronousBinary.MatrixAnalysis
