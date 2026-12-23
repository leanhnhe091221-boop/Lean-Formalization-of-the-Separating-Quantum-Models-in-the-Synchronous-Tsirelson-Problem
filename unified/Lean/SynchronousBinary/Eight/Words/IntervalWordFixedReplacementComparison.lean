import SynchronousBinary.Eight.Words.IntervalWordEightTableComparison

/-! Complete actual-ultrapower corner, replacement and comparison proofs. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection
open scoped ComplexOrder CStarAlgebra
theorem cycle_eight_comparison_of_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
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
    U (P 6)=1 → Ψ (scalarEmbedding (ClockScalar.q (cycleLevel S p R) (Equiv.refl _)))*P 6=0 →
    ∀ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra, IsStarProjection g → (∑ j, σ (g j j))=1 →
    (Real.sqrt (U (star (P 6-Ψ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g))*
      (P 6-Ψ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)))).re)^2≤
      cycleReplacementError S p R →
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  intro Φ Ψ T U _hfaith _hdiff _hnormal P hP hclock hmatch hTG hker g hg hgt hbound
  let x := cycleLevel S p R
  let G₀ := Φ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)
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
  have hH : (T (P₀*H₀)).re=(U (P 7*H₁)).re := by
    rw [hTcyc,hUcyc]
    exact congrArg Complex.re ((hpairs 7).2.2 256)
  obtain ⟨hb,hstart,hinterior⟩ := cycle_geometry hm S p hS R
  have horig := ClockInterval.original_projection_moments
    (cyclePartition hm S p R) x (fun i => (hx i).le) hx1
    (3/(2:ℝ)^(3+3*R)) (1/25) (by norm_num) hstart hinterior N ρ hρtr hρ g₀ hg₀ ht₀
  have hTG₀ := horig.2.1
  have hker₀ := horig.2.2.1
  have hgp := (ClockPartition.compression_isProjection (cyclePartition hm S p R).label
    (fun j => ⟨(cyclePartition hm S p R).first j,(cyclePartition hm S p R).label_first j⟩)
    x (fun i => (hx i).le) hx1 g hg).map Ψ
  have hgt' : U (Ψ (ClockPartition.compression (cyclePartition hm S p R).label x g))=1 := by
    rw [representedTrace_map,ClockPartition.compression_trace (cyclePartition hm S p R).label
      (cyclePartition hm S p R).surjective x (fun i => (hx i).le) hx1 σ hσtr,hgt]
  have h := clock_projection_comparison (amplification N) (amplification L) Φ Ψ ρ σ
    hρ hσ hρtr hσtr (1/(2:ℝ)^(7+S.sup id)) (by positivity) x (fun i => (hb i).1) hx1
    G₀ (P 6) (Ψ (ClockPartition.compression (cyclePartition hm S p R).label x g)) (P 7)
    hG₀ (hP 6) hgp (hP 7) t (cycleReplacementError S p R) ht hsmall
    hTG₀ hTG hgt' hker₀ hker hbound hH (congrArg Complex.re (hmatch 7 6).symm)
    (hpairs 6).1 (hpairs 6).2.1
  simpa only [G₀,StarAlgEquiv.symm_apply_apply,cycleComparisonError,cycleRemainderConstant] using h

end SynchronousBinary.IntervalWord
