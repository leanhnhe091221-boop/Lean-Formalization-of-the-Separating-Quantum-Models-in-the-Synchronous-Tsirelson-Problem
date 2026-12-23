import SynchronousBinary.Eight.Clocks.ClockDiffuseReplacement
import SynchronousBinary.Shared.Traces.VonNeumannVectorTrace

/-! Apply clock replacement to the concrete vector functional. Normality and faithfulness
are proved from this representation, not assumed as additional properties of the trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockInterval
open ClockCoordinates
open scoped ComplexOrder
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem exists_vector_clock_replacement (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (b η : ℝ) (hb : 0<b) (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (M : VonNeumannAlgebra (Space (Fin (n+1)) H))
    (Ω : Space (Fin (n+1)) H)
    (hcyclic : DenseRange (fun T : M.commutant.toStarSubalgebra =>
      (T : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) Ω))
    (htr : ∀ R T, (VonNeumannProjection.vectorTrace M Ω) (R*T)=(VonNeumannProjection.vectorTrace M Ω) (T*R))
    (hdiff : VonNeumannProjection.Diffuse M)
    (Q₀ Q₁ D G : M.toStarSubalgebra)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hG : IsStarProjection G) (htrace : (VonNeumannProjection.vectorTrace M Ω) G=1) (hsize : 1≤((VonNeumannProjection.vectorTrace M Ω) D).re)
    (hzero : (VonNeumannProjection.vectorTrace M Ω) (Q₀*G)=0) (hupper : ((VonNeumannProjection.vectorTrace M Ω) (Q₁*G)).re≤η) :
    Q₀*G=0 ∧ 0≤((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re ∧
    ((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re≤(4*(n+1:ℝ)^2/b)*η ∧
    ∃ E : M.toStarSubalgebra, ∃ g : Fiber J H →L[ℂ] Fiber J H,
      IsStarProjection E ∧ E≤D ∧ (VonNeumannProjection.vectorTrace M Ω) E=1 ∧ E*G=D*G ∧
      (Real.sqrt ((VonNeumannProjection.vectorTrace M Ω) (star (G-E)*(G-E))).re)^2=2*((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re ∧
      (Real.sqrt ((VonNeumannProjection.vectorTrace M Ω) (star (G-E)*(G-E))).re)^2≤(8*(n+1:ℝ)^2/b)*η ∧
      IsStarProjection g ∧
      g=(ClockSubspace.embedding P.label x).adjoint.comp
        ((E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H).comp (ClockSubspace.embedding P.label x)) ∧
      (ClockSubspace.embedding P.label x).comp (g.comp (ClockSubspace.embedding P.label x).adjoint)=
        (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) := by
  exact exists_clock_replacement P x hx hx1 b η hb hinterior M
    (VonNeumannProjection.vectorTrace M Ω) htr
    (VonNeumannProjection.vectorTrace_faithful M Ω hcyclic) hdiff
    (VonNeumannProjection.vectorTrace_normal M Ω)
    Q₀ Q₁ D G hQ₀ hQ₁ hD hG htrace hsize hzero hupper

end SynchronousBinary.ClockInterval
