import SynchronousBinary.Shared.Traces.DiffuseMatrixMomentRealization
import SynchronousBinary.Shared.Traces.TracialProjectionPairing

/-! Real matrix approximability supplies exact complex projection moments in
a diffuse factor. This is the input needed by raw clock rigidity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped ComplexOrder

lemma positive_trace_projection_product_im {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P Q : A)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : (τ (P*Q)).im=0 := by
  rw [TracialPositivePart.projection_pairing_eq_compression τ htr P Q hP]
  have hp : 0≤P*Q*P := by
    simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hQ.nonneg P
  exact (Complex.nonneg_iff.mp (τ.map_nonneg hp)).2.symm

theorem matrixApproximable_scaled_projection_diffuse_realization {A ι : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →ₚ[ℂ] ℂ) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (X : ι → A) (hX : ∀ i, IsStarProjection (X i)) (c : ℝ)
    (hm : MatrixApproximable (fun i j => ((c : ℂ)*ρ (X i*X j)).re)) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, τ (Q i*Q j)=(c : ℂ)*ρ (X i*X j) := by
  obtain ⟨dims,hd,M,τ,F,Q,hfactor,hdiff,h1,htr,hfaith,hnormal,hF,hQ,hmatch⟩ :=
    matrixApproximable_diffuse_factor_realization _ hm
  refine ⟨dims,hd,M,τ,F,Q,hfactor,hdiff,h1,htr,hfaith,hnormal,hF,hQ,?_⟩
  intro i j
  apply Complex.ext (hmatch i j)
  simp only [positive_trace_projection_product_im τ htr _ _ (hQ i) (hQ j),
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    positive_trace_projection_product_im ρ hρtr _ _ (hX i) (hX j),mul_zero,add_zero]

end SynchronousBinary.MatrixAnalysis
