import SynchronousBinary.Eight.Clocks.MatchedAmplifiedClockReplacement
import SynchronousBinary.Eight.Clocks.ClockProjectionComparison

/-! The eighth-projection analytic comparison with a constructed competitor.
Faithfulness, diffuseness and projection normality of the competing canonical
amplification are explicit; the replacement and its error are not assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.ClockInterval
open Matrix HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder CStarAlgebra
variable {n : ℕ} {J H K : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem matched_clock_projection_comparison (P : Partition n J) (x : Fin (n+1) → ℝ)
    (c : ℝ) (hc : 0<c) (hx : ∀ i, c≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix J J N.toStarSubalgebra) (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 x)) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let Ψ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) L
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let H₀ := Φ (scalarEmbedding (hamiltonian 256 x))
    let H₁ := Ψ (scalarEmbedding (hamiltonian 256 x))
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let P₀ := VonNeumannOrder.support (amplification N) (H₀+t • G₀)⁺
    (∀ Z, S (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M S →
    ∀ G P₈ : M.toStarSubalgebra, IsStarProjection G → IsStarProjection P₈ →
    S G=T G₀ → S (R₀*G)=T (Q₀*G₀) → S (R₁*G)=T (Q₁*G₀) →
    (T (P₀*H₀)).re=(S (P₈*H₁)).re → (T (P₀*G₀)).re=(S (P₈*G)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G₀)=
      S (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G₀)=S (Ψ (scalarEmbedding (ClockScalar.Y x))*G) →
    ∃ g : Matrix J J L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ S G'=1 ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2≤16*a*(n+1:ℝ)^2/b ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g)≤
        2/(257*c)*Real.sqrt (16*a*(n+1:ℝ)^2/b)+
          (2*(Fintype.card (Fin (n+1) ⊕ Fin (n+1)):ℝ)*
            FiniteSpectral.normalFormBound (levels 256 x))*t := by
  dsimp only
  intro hfaith hdiff hnormal G P₈ hG hP₈ hdiag hmatch₀ hmatch₁ hPH hPG hAG hYG
  have hx0 (i : Fin (n+1)) : 0≤x i := hc.le.trans (hx i)
  obtain ⟨hG₀,hTG₀,hker₀,_,_⟩ := original_projection_moments P x hx0 hx1 a b hb
    hstart hinterior N ρ hρtr hρ g₀ hg₀ ht₀
  obtain ⟨hker,hTG,g,hg,hgt,hgproj,_,hgtrace,_,_,hbound⟩ :=
    matched_amplified_replacement P x hx0 hx1 a b hb hstart hinterior N L ρ σ hρ hσ
      hρtr hσtr g₀ hg₀ ht₀ hfaith hdiff hnormal G hG hdiag hmatch₀ hmatch₁
  refine ⟨g,hg,hgt,hgproj,hgtrace,hbound,?_⟩
  have h := clock_projection_comparison (amplification N) (amplification L)
    (amplificationEquiv N) (amplificationEquiv L) ρ σ hρ hσ hρtr hσtr c hc x hx hx1
    _ G _ P₈ hG₀ hG hgproj hP₈ t (16*a*(n+1:ℝ)^2/b) ht hsmall
    hTG₀ hTG hgtrace hker₀ hker hbound hPH hPG hAG hYG
  simpa only [StarAlgEquiv.symm_apply_apply] using h

end SynchronousBinary.ClockInterval
