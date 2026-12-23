import SynchronousBinary.Eight.Clocks.ClockAmplificationCoordinates
import SynchronousBinary.Eight.Clocks.ClockMatrixPullback
import SynchronousBinary.Eight.Clocks.ClockTracialLeakage
import SynchronousBinary.Eight.Clocks.ClockScalarPlanes
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! The seventh projection constructed from the partition has trace one,
zero first-clock pairing and the required small second-clock pairing. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockInterval
open Matrix HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem original_projection_moments (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, ρ (a*b)=ρ (b*a)) (hρ : ρ 1=1)
    (g : Matrix J J N.toStarSubalgebra) (hg : IsStarProjection g) (ht : (∑ j, ρ (g j j))=1) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let T := representedTrace Φ ρ
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let G := Φ (ClockPartition.compression P.label x g)
    IsStarProjection G ∧ T G=1 ∧ Q₀*G=0 ∧ T (Q₀*G)=0 ∧ (T (Q₁*G)).re≤2*a := by
  let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) N
  let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
  let T := representedTrace Φ ρ
  let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
  let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
  let D := Φ (ClockPartition.compression P.label x (1 : Matrix J J N.toStarSubalgebra))
  let G := Φ (ClockPartition.compression P.label x g)
  have hG : IsStarProjection G :=
    (ClockPartition.compression_isProjection P.label P.surjective x hx hx1 g hg).map Φ
  have hTG : T G=1 := by
    rw [show T G=∑ i, ρ (ClockPartition.compression P.label x g i i) from representedTrace_map Φ ρ _,
      ClockPartition.compression_trace P.label P.surjective x hx hx1 ρ htr,ht]
  have hs : D*G=G := by
    change Φ _*Φ _=Φ _
    rw [←map_mul,ClockPartition.compression_supported P.label P.surjective x hx hx1]
  have hzero : Q₀*G=0 := partition_supported_clock_zero P x hx hx1 M.toStarSubalgebra
    Q₀ D G (represented_clock_q N x _) (represented_partition_projection N P.label x) hs
  refine ⟨hG,hTG,hzero,?_,?_⟩
  · change T (Q₀*G)=0
    rw [hzero,map_zero]
  · have hi := interval_estimates (H := H) P x hx hx1 a b hb hstart hinterior
    have hQ₁ : IsStarProjection Q₁ :=
      ((ClockScalar.q_projection x _ hx hx1).map scalarEmbedding).map Φ
    have hbound := OperatorTrace.projection_range_trace_bound M.toStarSubalgebra T
      (representedTrace_properties Φ ρ hρ htr).2 Q₁ G hQ₁ hG (2*a) (fun u => by
        rw [show Q₁.val=ClockCoordinates.q x (finRotate (n+1)).symm from represented_clock_q N x _]
        apply hi.2.1
        have he := congrArg (fun R : M.toStarSubalgebra => R.val u) hs
        change D.val (G.val u)=G.val u at he
        rwa [show D.val=ClockSubspace.projection P.label x from represented_partition_projection N P.label x] at he)
    change (T (Q₁*G)).re≤2*a*(T G).re at hbound
    rw [hTG,Complex.one_re,mul_one] at hbound
    exact hbound

end SynchronousBinary.ClockInterval
