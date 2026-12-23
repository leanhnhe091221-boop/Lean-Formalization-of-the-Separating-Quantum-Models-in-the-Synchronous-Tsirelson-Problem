import SynchronousBinary.Eight.Words.IntervalWordEightDefinitions
import SynchronousBinary.Eight.Words.IntervalWordProjectionComparison
import SynchronousBinary.Eight.Words.IntervalWordClockData
import SynchronousBinary.Eight.Clocks.ClockMomentReconstruction

/-! The complete eight-by-eight moment table implies all reconstructed
pairings needed by the actual-word spectral comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection
open scoped ComplexOrder CStarAlgebra

theorem cycle_eight_table_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R))) :
    let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace Φ ρ
    let U := representedTrace Ψ σ
    (∀ Z, U (star Z*Z)=0 → Z=0) →
    Diffuse (amplification (I := Cycle S p R ⊕ Cycle S p R) L) →
    NormalOnProjections (amplification (I := Cycle S p R ⊕ Cycle S p R) L) U →
    ∀ P : Fin 8 → (amplification (I := Cycle S p R ⊕ Cycle S p R) L).toStarSubalgebra,
    (∀ i, IsStarProjection (P i)) →
    (∀ i : Fin 6, P (i.castAdd 2)=Ψ (scalarEmbedding (cycleClock S p R i))) →
    (∀ i j, U (P i*P j)=T (cycleEight hm S p R N g₀ t i*cycleEight hm S p R N g₀ t j)) →
    ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  intro Φ Ψ T U hfaith hdiff hnormal P hP hclock hmatch
  let x := cycleLevel S p R
  let G₀ := cycleEight hm S p R N g₀ t 6
  let P₀ := cycleEight hm S p R N g₀ t 7
  let H₀ := Φ (scalarEmbedding (hamiltonian 256 x))
  let H₁ := Ψ (scalarEmbedding (hamiltonian 256 x))
  obtain ⟨_,_,hx,hx1,_,hrec,_,_⟩ := cycle_clock_data hm S p hS R
  have hG₀ : IsStarProjection G₀ :=
    (ClockPartition.compression_isProjection (cyclePartition hm S p R).label
      (fun j => ⟨(cyclePartition hm S p R).first j,(cyclePartition hm S p R).label_first j⟩)
      x (fun i => (hx i).le) hx1 g₀ hg₀).map Φ
  have hTcyc := (representedTrace_properties Φ ρ hρ hρtr).2
  have hUcyc := (representedTrace_properties Ψ σ hσ hσtr).2
  have hpairs (j : Fin 8) :
      T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*cycleEight hm S p R N g₀ t j)=
        U (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*P j) ∧
      T (Φ (scalarEmbedding (ClockScalar.Y x))*cycleEight hm S p R N g₀ t j)=
        U (Ψ (scalarEmbedding (ClockScalar.Y x))*P j) ∧
      ∀ γ : ℝ, T (Φ (scalarEmbedding (hamiltonian γ x))*cycleEight hm S p R N g₀ t j)=
        U (Ψ (scalarEmbedding (hamiltonian γ x))*P j) := by
    apply ClockScalar.matched_clock_reconstructed_pairings
      (Φ.toAlgEquiv.toAlgHom.comp scalarEmbedding.toAlgHom) (Ψ.toAlgEquiv.toAlgHom.comp scalarEmbedding.toAlgHom)
      T.toLinearMap U.toLinearMap _ _ x
      (finRotate ((word m S p R).length-1+1)).symm (cycleDigit S p R)
      (1/BinaryWord.periodicFraction (word m S p R)) (fun i => (hx i).le) hx1
      (by simpa only [Equiv.symm_symm] using hrec) (cycleOrigin S p R)
    intro i
    have h := (hmatch (i.castAdd 2) j).symm
    rw [hclock,cycleEight_clock] at h
    exact h
  have htrace : U (P 6)=T G₀ := by
    have h := hmatch 6 6
    rw [(hP 6).isIdempotentElem.eq,hG₀.isIdempotentElem.eq] at h
    exact h
  have hq (i : Fin 6) : U (Ψ (scalarEmbedding (cycleClock S p R i))*P 6)=
      T (Φ (scalarEmbedding (cycleClock S p R i))*G₀) := by
    have h := hmatch (i.castAdd 2) 6
    rw [hclock,cycleEight_clock] at h
    exact h
  have hH : (T (P₀*H₀)).re=(U (P 7*H₁)).re := by
    rw [hTcyc,hUcyc]
    exact congrArg Complex.re ((hpairs 7).2.2 256)
  obtain ⟨g,hg,htg,_,_,_,hcoef⟩ := cycle_projection_comparison hm S p hS R N L ρ σ hρ hσ
    hρtr hσtr g₀ hg₀ ht₀ t ht hsmall hfaith hdiff hnormal (P 6) (P 7) (hP 6) (hP 7)
    htrace (hq 1) (hq 3) hH (congrArg Complex.re (hmatch 7 6).symm)
    (hpairs 6).1 (hpairs 6).2.1
  exact ⟨g,hg,htg,hcoef⟩

end SynchronousBinary.IntervalWord
