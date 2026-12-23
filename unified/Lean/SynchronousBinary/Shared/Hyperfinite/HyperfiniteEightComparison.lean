import SynchronousBinary.Shared.Hyperfinite.HyperfiniteSevenEight
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder CStarAlgebra

theorem cycleEight_seventh {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (t : ℝ) : cycleEight hm S p R N g t 6=
      HilbertMatrix.amplificationEquiv N
        (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g) := by
  rfl

theorem cycleEight_first_seven {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (s t : ℝ) (i : Fin 7) :
    cycleEight hm S p R N g s i.castSucc=cycleEight hm S p R N g t i.castSucc := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (cycleEight_seventh hm S p R N g s).trans (cycleEight_seventh hm S p R N g t).symm
  · exact (cycleEight_clock hm S p R N g s j).trans (cycleEight_clock hm S p R N g t j).symm


theorem cycle_raw_eight_competitor {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (hnormal : NormalOnPositive M τ)
    (hcorner : ∀ (E : M.toStarSubalgebra), IsStarProjection E → E≠0 →
      ∀ T : Fin m → M.toStarSubalgebra, (∀ i, 0≤T i) → (∑ i, T i=E) →
      (∀ i, E*T i*E=T i) → MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re))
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
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  have h7 (i j : Fin 7) : τ (P i.castSucc*P j.castSucc)=
      1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ 0 i.castSucc*cycleEight hm S p R N₀ g₀ 0 j.castSucc) := by
    exact (hmatch i.castSucc j.castSucc).trans
      (congrArg (fun z => 1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N₀) ρ z)
        (congrArg₂ (fun a b => a*b) (cycleEight_first_seven hm S p R N₀ g₀ t 0 i)
          (cycleEight_first_seven hm S p R N₀ g₀ t 0 j)))
  exact (cycle_raw_seven_replacement hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀
    M hfactor hdiffuse τ hτ htr hfaith hnormal hcorner (fun i : Fin 7 => P i.castSucc) (fun i => hP _) h7).elim (fun L h =>
    h.elim (fun hL h => h.elim (fun N h => h.elim (fun σ h => h.elim (fun Φ h =>
      h.elim (fun g h => by
        exact ⟨L,hL,N,σ,g,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht hsmall P hP (fun _ => rfl) hmatch⟩))))))

theorem hyperfinite_eight_competitor {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (P : Fin 8 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, Hyperfinite.ultrapowerNormalTrace (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:Hyperfinite.UltrapowerHilbert →L[ℂ] Hyperfinite.UltrapowerHilbert).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact cycle_raw_eight_competitor hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall
    Hyperfinite.ultrapowerAlgebra Hyperfinite.ultrapowerAlgebra_isFactor Hyperfinite.ultrapowerAlgebra_diffuse
    Hyperfinite.ultrapowerNormalTrace Hyperfinite.ultrapowerNormalTrace_one
    Hyperfinite.ultrapowerNormalTrace_cyclic Hyperfinite.ultrapowerNormalTrace_faithful
    Hyperfinite.ultrapowerNormalTrace_normal Hyperfinite.normal_ultrapower_corner_povm_approximable
    P hP hmatch

end SynchronousBinary.IntervalWord
