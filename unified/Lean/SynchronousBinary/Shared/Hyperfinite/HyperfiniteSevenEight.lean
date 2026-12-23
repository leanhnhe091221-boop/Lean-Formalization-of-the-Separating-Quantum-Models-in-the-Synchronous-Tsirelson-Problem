import SynchronousBinary.Eight.Words.IntervalWordRawSevenReplacement
import SynchronousBinary.Shared.Hyperfinite.HyperfiniteCornerPOVM

/-! Complete actual-ultrapower corner, replacement and comparison proofs. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
theorem hyperfinite_seven_eight_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (P : Fin 7 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, Hyperfinite.ultrapowerNormalTrace (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ 0 i.castSucc*cycleEight hm S p R N₀ g₀ 0 j.castSucc)) :
    ∃ (L : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:Hyperfinite.UltrapowerHilbert →L[ℂ] Hyperfinite.UltrapowerHilbert).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (Φ : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        (∀ a, (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*Hyperfinite.ultrapowerNormalTrace a) ∧
        let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
        let F := Φ.trans Ψ
        let U := representedTrace Ψ σ
        let G' := Ψ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)
        let D := Ψ (ClockPartition.compression (cyclePartition hm S p R).label
          (cycleLevel S p R) (1 : Matrix (Fin m) (Fin m) N.toStarSubalgebra))
        (∀ i : Fin 6, F (P i.castSucc)=Ψ (scalarEmbedding (cycleClock S p R i))) ∧
        Ψ (scalarEmbedding (ClockScalar.q (cycleLevel S p R) (Equiv.refl _)))*F (P 6)=0 ∧
        U (F (P 6))=1 ∧ IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        IsStarProjection G' ∧ G'≤D ∧ U G'=1 ∧ G'*F (P 6)=D*F (P 6) ∧
        (Real.sqrt (U (star (F (P 6)-G')*(F (P 6)-G'))).re)^2=2*(U ((1-D)*F (P 6))).re ∧
        (Real.sqrt (U (star (F (P 6)-G')*(F (P 6)-G'))).re)^2≤cycleReplacementError S p R ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        ∀ (t : ℝ), 0<t → t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)) →
        ∀ P₈ : Fin 8 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra, (∀ i, IsStarProjection (P₈ i)) →
        (∀ i : Fin 7, P₈ i.castSucc=P i) →
        (∀ i j, Hyperfinite.ultrapowerNormalTrace (P₈ i*P₈ j)=1/(2*(word m S p R).length:ℂ)*
          representedTrace (amplificationEquiv N₀) ρ
            (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) →
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact cycle_raw_seven_replacement hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀
    Hyperfinite.ultrapowerAlgebra Hyperfinite.ultrapowerAlgebra_isFactor Hyperfinite.ultrapowerAlgebra_diffuse
    Hyperfinite.ultrapowerNormalTrace Hyperfinite.ultrapowerNormalTrace_one
    Hyperfinite.ultrapowerNormalTrace_cyclic Hyperfinite.ultrapowerNormalTrace_faithful
    Hyperfinite.ultrapowerNormalTrace_normal Hyperfinite.normal_ultrapower_corner_povm_approximable
    P hP hmatch

end SynchronousBinary.IntervalWord
