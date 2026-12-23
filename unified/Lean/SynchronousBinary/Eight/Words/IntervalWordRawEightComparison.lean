import SynchronousBinary.Eight.Words.IntervalWordCanonicalRigidity
import SynchronousBinary.Eight.Words.IntervalWordEightProjections
import SynchronousBinary.Eight.Words.IntervalWordEightTableComparison

/-! Raw eight-projection moment matching in a diffuse finite factor yields
the coefficient-algebra competitor and the actual-word comparison bound.
Rigidity coordinates, trace structure and reconstructed pairings are derived. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder CStarAlgebra

theorem cycle_raw_eight_comparison_coordinates {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hnormal : NormalOnPositive M τ)
    (P : Fin 8 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:K →L[ℂ] K).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        (∀ a, (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*τ a) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  have h6 (i j : Fin 6) : τ (P (i.castAdd 2)*P (j.castAdd 2))=
      ClockScalar.trace (cycleClock S p R i*cycleClock S p R j) :=
    (hmatch _ _).trans (cycleEight_clock_moments hm S p R N₀ ρ hρ g₀ t i j)
  obtain ⟨L,hL,N,Φ,σ,hN,hn,hσ,hσtr,hσfaith,htrace,hclock,hUfaith,hUdiff,hUnpos,hUnproj⟩ :=
    cycle_clock_canonical_rigidity hm S p hS R M hfactor hdiffuse τ htr hfaith hτ hnormal
      (fun i : Fin 6 => P (i.castAdd 2)) (fun i => hP _) h6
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
    P (cycleEight hm S p R N₀ g₀ t)
    (by simpa only [T,PositiveLinearMap.coe_toLinearMap,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using hmatch)
  obtain ⟨g,hg,hgt,hbound⟩ := cycle_eight_table_comparison hm S p hS R N₀ N ρ σ hρ hσ
    hρtr hσtr g₀ hg₀ ht₀ t ht hsmall hUfaith hUdiff hUnproj (fun i => F (P i))
    (fun i => (hP i).map F) hclock htable
  have hΦtrace (a : M.toStarSubalgebra) :
      (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*τ a := by
    have h := htrace a
    change representedTrace Ψ σ (Ψ (Φ a))=_ at h
    rw [representedTrace_map] at h
    exact h
  exact ⟨L,hL,N,σ,g,Φ,hN,hn,hσ,hσtr,hσfaith,hg,hgt,hΦtrace,hbound⟩

theorem cycle_raw_eight_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hnormal : NormalOnPositive M τ)
    (P : Fin 8 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:K →L[ℂ] K).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  obtain ⟨L,hL,N,σ,g,Φ,hN,hn,hσ,hσtr,hσfaith,hg,hgt,_,hbound⟩ :=
    cycle_raw_eight_comparison_coordinates hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀
      t ht hsmall M hfactor hdiffuse τ hτ htr hfaith hnormal P hP hmatch
  exact ⟨L,hL,N,σ,g,hN,hn,hσ,hσtr,hσfaith,hg,hgt,hbound⟩

end SynchronousBinary.IntervalWord
