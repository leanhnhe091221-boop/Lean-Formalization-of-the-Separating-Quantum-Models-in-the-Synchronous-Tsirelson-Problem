import SynchronousBinary.Eight.Clocks.ClockQuadraticLipschitz
import SynchronousBinary.Shared.Projections.DiagonalProjectionComparison
import SynchronousBinary.Eight.Clocks.ClockHorizontalTrace

/-! The analytic eighth-projection comparison, including a trace-one
replacement in the competing algebra. The first-order identity is derived
from kernel support and clock moments. The matching representation and
replacement estimate remain explicit hypotheses here. -/
noncomputable section
namespace SynchronousBinary.ClockTrace
open MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {I A B V W : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem clock_projection_comparison
    (M : VonNeumannAlgebra V) (N : VonNeumannAlgebra W)
    (Φ : Matrix (I ⊕ I) (I ⊕ I) A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (Ψ : Matrix (I ⊕ I) (I ⊕ I) B ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (c : ℝ) (hc : 0<c) (x : I → ℝ) (hx : ∀ i, c≤x i)
    (hx1 : ∀ i, x i≤1)
    (G : M.toStarSubalgebra) (U U' P : N.toStarSubalgebra)
    (hG : IsStarProjection G) (hU : IsStarProjection U)
    (hU' : IsStarProjection U') (hP : IsStarProjection P)
    (t ε : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 x)) :
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let H := Φ (scalarEmbedding (hamiltonian 256 x))
    let K := Ψ (scalarEmbedding (hamiltonian 256 x))
    let P₀ := VonNeumannOrder.support M (H+t • G)⁺
    T G=1 → S U=1 → S U'=1 →
    Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl I)))*G=0 →
    Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl I)))*U=0 →
    (Real.sqrt (S (star (U-U')*(U-U'))).re)^2≤ε →
    (T (P₀*H)).re=(S (P*K)).re →
    (T (P₀*G)).re=(S (P*U)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*G)=
      S (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*U) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G)=S (Ψ (scalarEmbedding (ClockScalar.Y x))*U) →
    amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x)) (Φ.symm G)-
      amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x)) (Ψ.symm U')≤
      2/(257*c)*Real.sqrt ε+
        (2*(Fintype.card (I ⊕ I):ℝ)*FiniteSpectral.normalFormBound (levels 256 x))*t := by
  classical
  dsimp only
  intro htG htU htU' hkerG hkerU herror hPH hPG hAG hYG
  have hxpos (i : I) : 0<x i := hc.trans_le (hx i)
  have hν := levels_ne_zero 256 (by norm_num) x hxpos
  have hlinear : ((representedTrace Φ ρ) (Φ (scalarEmbedding (horizontal (I := I)))*G)).re=
      ((representedTrace Ψ σ) (Ψ (scalarEmbedding (horizontal (I := I)))*U)).re := by
    rw [horizontal_trace_of_kernel Φ (representedTrace Φ ρ)
        (representedTrace_properties Φ ρ hρ hρtr).2 x (fun i => (hxpos i).le) hx1 G hG hkerG,
      horizontal_trace_of_kernel Ψ (representedTrace Ψ σ)
        (representedTrace_properties Ψ σ hσ hσtr).2 x (fun i => (hxpos i).le) hx1 U hU hkerU,
      htG,htU,hAG,hYG]
  have hh := diagonal_projection_comparison M N Φ Ψ ρ σ hρ hσ hρtr hσtr
    (levels 256 x) hν G U P hG hU hP t ht hsmall
  dsimp only at hh
  rw [positiveDiagonal_levels 256 (by norm_num) x hxpos] at hh
  have hh' := hh hPH hPG hlinear
  rw [diagonalQuadratic_levels ρ 256 (by norm_num) x hxpos,
    diagonalQuadratic_levels σ 256 (by norm_num) x hxpos] at hh'
  have hdiff := clock_projection_coefficient_error σ c hc x hx
    (Ψ.symm U) (Ψ.symm U') (hU.map Ψ.symm) (hU'.map Ψ.symm) htU htU'
  have hn : matrixTraceNorm σ (Ψ.symm U-Ψ.symm U')=
      Real.sqrt ((representedTrace Ψ σ) (star (U-U')*(U-U'))).re := by
    rw [matrixTraceNorm_represented Ψ σ]
    simp only [map_sub,Ψ.apply_symm_apply]
  rw [hn] at hdiff
  have hb := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le herror)
    (show 0≤2/(257*c) by positivity)
  have hd := (le_abs_self _).trans (hdiff.trans hb)
  rw [amplifiedQuadratic_diagonal M Φ ρ hρ hρtr _ hν G hG.isSelfAdjoint
      (IsStarProjection.norm_le _ hG),
    amplifiedQuadratic_diagonal N Ψ σ hσ hσtr _ hν U' hU'.isSelfAdjoint
      (IsStarProjection.norm_le _ hU'),
    diagonalQuadratic_levels ρ 256 (by norm_num) x hxpos,
    diagonalQuadratic_levels σ 256 (by norm_num) x hxpos]
  linarith

end SynchronousBinary.ClockTrace
