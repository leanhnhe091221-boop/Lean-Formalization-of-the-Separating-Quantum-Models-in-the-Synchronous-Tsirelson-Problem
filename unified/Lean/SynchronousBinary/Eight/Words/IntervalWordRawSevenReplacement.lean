import SynchronousBinary.Eight.Words.IntervalWordSevenTableReplacement
import SynchronousBinary.Eight.Words.IntervalWordFixedReplacementComparison
import SynchronousBinary.Shared.Projections.CornerApproximationProjectionBlocks

/-! Complete actual-ultrapower corner, replacement and comparison proofs. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
theorem cycle_raw_seven_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hnormal : NormalOnPositive M τ)
    (hcorner : ∀ (E : M.toStarSubalgebra), IsStarProjection E → E≠0 →
      ∀ T : Fin m → M.toStarSubalgebra, (∀ i, 0≤T i) → (∑ i, T i=E) →
      (∀ i, E*T i*E=T i) → MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re))
    (P : Fin 7 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ 0 i.castSucc*cycleEight hm S p R N₀ g₀ 0 j.castSucc)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:K →L[ℂ] K).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        (∀ a, (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*τ a) ∧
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
        ∀ P₈ : Fin 8 → M.toStarSubalgebra, (∀ i, IsStarProjection (P₈ i)) →
        (∀ i : Fin 7, P₈ i.castSucc=P i) →
        (∀ i j, τ (P₈ i*P₈ j)=1/(2*(word m S p R).length:ℂ)*
          representedTrace (amplificationEquiv N₀) ρ
            (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) →
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h6 (i j : Fin 6) : τ (P i.castSucc*P j.castSucc)=
      ClockScalar.trace (cycleClock S p R i*cycleClock S p R j) :=
    (hmatch _ _).trans (cycleEight_clock_moments hm S p R N₀ ρ hρ g₀ 0 i j)
  obtain ⟨L,hL,N,Φ,σ,hN,hn,hσ,hσtr,hσfaith,htrace,hclock,hUfaith,hUdiff,hUnpos,hUnproj⟩ :=
    cycle_clock_canonical_rigidity hm S p hS R M hfactor hdiffuse τ htr hfaith hτ hnormal
      (fun i : Fin 6 => P i.castSucc) (fun i => hP _) h6
  let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
  let F := Φ.trans Ψ
  let U := representedTrace Ψ σ
  let T := representedTrace (amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N₀) ρ
  have hw : 0<(word m S p R).length :=
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  have hd : (0:ℝ)<2*(word m S p R).length := mul_pos (by norm_num) (Nat.cast_pos.mpr hw)
  have htable := scaled_starEquiv_moments F τ.toLinearMap U.toLinearMap T.toLinearMap
    (2*(word m S p R).length) hd
    (by simpa only [U,F,Ψ,PositiveLinearMap.coe_toLinearMap,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using htrace)
    P (fun i : Fin 7 => cycleEight hm S p R N₀ g₀ 0 i.castSucc)
    (by simpa only [T,PositiveLinearMap.coe_toLinearMap,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using hmatch)
  obtain ⟨hker,hTG,g,hg,hgt,hgp,hgD,hgtrace,hgprod,hgexact,hbound⟩ :=
    cycle_seven_table_replacement hm S p hS R N₀ N ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀
      hUfaith hUdiff hUnproj (fun i => F (P i)) (fun i => (hP i).map F) hclock htable
  have hΦtrace (a : M.toStarSubalgebra) :
      (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*τ a := by
    have h := htrace a
    change representedTrace Ψ σ (Ψ (Φ a))=_ at h
    rw [representedTrace_map] at h
    exact h
  have hb := (cycle_geometry hm S p hS R).1
  have hx (i : Cycle S p R) : 0≤cycleLevel S p R i :=
    (by positivity : (0:ℝ)≤1/(2:ℝ)^(7+S.sup id)).trans (hb i).1
  have happ := MatrixAnalysis.corner_approximable_clock_projection_blocks τ hcorner σ hσtr Φ
    (2*(word m S p R).length) hd.ne'
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hΦtrace)
    (cyclePartition hm S p R).label (cyclePartition hm S p R).surjective
    (cycleLevel S p R) hx (fun i => (hb i).2) g hg hgt
  refine ⟨L,hL,N,σ,Φ,g,hN,hn,hσ,hσtr,hσfaith,hΦtrace,hclock,hker,hTG,hg,hgt,
    hgp,hgD,hgtrace,hgprod,hgexact,hbound,happ,?_⟩
  intro t ht hsmall P₈ hP₈ hsame hmatch₈
  have htable₈ := scaled_starEquiv_moments F τ.toLinearMap U.toLinearMap T.toLinearMap
    (2*(word m S p R).length) hd
    (by simpa only [U,F,Ψ,PositiveLinearMap.coe_toLinearMap,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using htrace)
    P₈ (cycleEight hm S p R N₀ g₀ t)
    (by simpa only [T,PositiveLinearMap.coe_toLinearMap,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using hmatch₈)
  have hclock₈ (i : Fin 6) : F (P₈ (i.castAdd 2))=Ψ (scalarEmbedding (cycleClock S p R i)) := by
    exact (congrArg F (hsame i.castSucc)).trans (hclock i)
  have hG : F (P₈ 6)=F (P 6) := congrArg F (hsame 6)
  exact cycle_eight_comparison_of_replacement hm S p hS R N₀ N ρ σ hρ hσ hρtr hσtr
    g₀ hg₀ ht₀ t ht hsmall hUfaith hUdiff hUnproj (fun i => F (P₈ i))
    (fun i => (hP₈ i).map F) hclock₈ htable₈ (hG.symm ▸ hTG) (hG.symm ▸ hker) g hg hgt
    (hG.symm ▸ hbound)

end SynchronousBinary.IntervalWord
