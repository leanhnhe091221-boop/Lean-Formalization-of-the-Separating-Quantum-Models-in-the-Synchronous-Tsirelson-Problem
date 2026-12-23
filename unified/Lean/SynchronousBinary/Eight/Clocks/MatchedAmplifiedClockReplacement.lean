import SynchronousBinary.Eight.Clocks.ClockAmplifiedReplacement
import SynchronousBinary.Eight.Clocks.ClockOriginalProjectionMoments

/-! Matching the original seventh projection's moments constructs an actual
trace-one competing matrix projection over the second coefficient algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.ClockInterval
open Matrix HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder
variable {n : ℕ} {J H K : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem matched_amplified_replacement (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix J J N.toStarSubalgebra) (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let Ψ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) L
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let D := Ψ (ClockPartition.compression P.label x (1 : Matrix J J L.toStarSubalgebra))
    (∀ Z, S (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M S →
    ∀ G : M.toStarSubalgebra, IsStarProjection G →
    S G=T G₀ → S (R₀*G)=T (Q₀*G₀) → S (R₁*G)=T (Q₁*G₀) →
    R₀*G=0 ∧ S G=1 ∧ ∃ g : Matrix J J L.toStarSubalgebra,
      IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ G'≤D ∧ S G'=1 ∧ G'*G=D*G ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2=2*(S ((1-D)*G)).re ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2≤16*a*(n+1:ℝ)^2/b := by
  dsimp only
  intro hfaith hdiff hnormal G hG hdiag hmatch₀ hmatch₁
  obtain ⟨_,ht,hzero,hzeroTrace,hupper⟩ := original_projection_moments P x hx hx1
    a b hb hstart hinterior N ρ hρtr hρ g₀ hg₀ ht₀
  have htG := hdiag.trans ht
  have hz := hmatch₀.trans hzeroTrace
  have hu := hupper
  rw [←hmatch₁] at hu
  obtain ⟨hker,g,hg,hgt,hgproj,hgsupp,hgtrace,hgmult,hgeq,hgbound⟩ :=
    exists_amplified_clock_replacement P x hx hx1 b (2*a) hb hinterior L σ hσ hσtr
      hfaith hdiff hnormal G hG htG hz hu
  refine ⟨hker,htG,g,hg,hgt,hgproj,hgsupp,hgtrace,hgmult,hgeq,?_⟩
  convert hgbound using 1
  ring

end SynchronousBinary.ClockInterval
