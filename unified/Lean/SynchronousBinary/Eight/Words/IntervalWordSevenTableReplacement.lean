import SynchronousBinary.Eight.Words.IntervalWordRawEightComparison
import SynchronousBinary.Eight.Words.IntervalWordProjectionReplacement

/-! Complete actual-ultrapower corner, replacement and comparison proofs. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
theorem cycle_seven_table_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1) :
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace (amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N) ρ
    let U := representedTrace Ψ σ
    let M := amplification (I := Cycle S p R ⊕ Cycle S p R) L
    let Q := Ψ (scalarEmbedding (ClockScalar.q (cycleLevel S p R) (Equiv.refl _)))
    let D := Ψ (ClockPartition.compression (cyclePartition hm S p R).label
      (cycleLevel S p R) (1 : Matrix (Fin m) (Fin m) L.toStarSubalgebra))
    (∀ Z, U (star Z*Z)=0 → Z=0) → Diffuse M → NormalOnProjections M U →
    ∀ P : Fin 7 → M.toStarSubalgebra, (∀ i, IsStarProjection (P i)) →
    (∀ i : Fin 6, P i.castSucc=Ψ (scalarEmbedding (cycleClock S p R i))) →
    (∀ i j, U (P i*P j)=T
      (cycleEight hm S p R N g₀ 0 i.castSucc*cycleEight hm S p R N g₀ 0 j.castSucc)) →
    Q*P 6=0 ∧ U (P 6)=1 ∧ ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra,
      IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)
      IsStarProjection G' ∧ G'≤D ∧ U G'=1 ∧ G'*P 6=D*P 6 ∧
      (Real.sqrt (U (star (P 6-G')*(P 6-G'))).re)^2=2*(U ((1-D)*P 6)).re ∧
      (Real.sqrt (U (star (P 6-G')*(P 6-G'))).re)^2≤cycleReplacementError S p R := by
  intro Ψ T U M Q D hfaith hdiff hnormal P hP hclock hmatch
  have hG₀ := cycleEight_isProjection hm S p hS R N g₀ hg₀ 0 6
  have hdiag : U (P 6)=T (cycleEight hm S p R N g₀ 0 6) := by
    have h := hmatch 6 6
    change U (P 6*P 6)=T (cycleEight hm S p R N g₀ 0 6*cycleEight hm S p R N g₀ 0 6) at h
    rw [(hP 6).isIdempotentElem.eq,hG₀.isIdempotentElem.eq] at h
    exact h
  have hq (i : Fin 6) : U (Ψ (scalarEmbedding (cycleClock S p R i))*P 6)=
      T (amplificationEquiv N (scalarEmbedding (cycleClock S p R i))*cycleEight hm S p R N g₀ 0 6) := by
    have h := hmatch i.castSucc 6
    rw [hclock] at h
    have he : i.castSucc.castSucc=i.castAdd 2 := rfl
    rw [he,cycleEight_clock] at h
    exact h
  exact cycle_matched_replacement hm S p hS R N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀
    hfaith hdiff hnormal (P 6) (hP 6) hdiag (hq 1) (hq 3)

end SynchronousBinary.IntervalWord
