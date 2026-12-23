import SynchronousBinary.Eight.Clocks.MatchedClockSixCoordinates
import SynchronousBinary.Shared.Projections.FiniteCornerRepresentation
import SynchronousBinary.Shared.Projections.CornerNormality
import SynchronousBinary.Matrix.Analysis.MatrixCoefficientEquiv

/-! All six clock projections are exactly the paper's scalar matrices tensored with
one, in the same concrete finite-factor coordinates obtained from raw moments. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor ProjectionCorner OperatorCorner
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_six_von_neumann_coordinates (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
            (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        K.starProjection=(L:H →L[ℂ] H) ∧
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
        L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
        P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
        let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
          Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
        (∀ a i j, extend K (Φ a i j:K →L[ℂ] K)=
          (star (W i)*a*W j:M.toStarSubalgebra)) ∧
        Φ A₀=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:N.toStarSubalgebra))
          (fun _ => 0)) ∧
        Φ (P 4)=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:N.toStarSubalgebra) else 0)
          (fun _ => 0)) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
        Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 2)=(fun i j => ClockScalar.p z (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 3)=(fun i j => ClockScalar.q z (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 5)=(fun i j => ClockScalar.Z z (finRotate (Fintype.card I)).symm
          (fun i => e ((π.symm^(i:ℕ)) i₀)) ⟨0,Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ i j • (1:N.toStarSubalgebra)) := by
  obtain ⟨V₀,V₁,U,L,hL,Φ₀,σ,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hLE,hAL,htL,hEFone,
      hq₀,hq₁,hZ,hΦ₀,hΦ₀inv,hA,hB,hcenter,hσ,hσ1,hσtr,hσpos,hσfaith,htrace,hpc,hqc,hpc₂,hqc₂,hzc⟩ :=
    matched_clock_six_coordinates M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch
  let K := (L:H →L[ℂ] H).range.topologicalClosure
  obtain ⟨N,Ψ,ρ,hK,hN,hΨ,hρ,hρ1,hρtr,hρfaith⟩ :=
    represented_finite_corner M L hL hcenter σ hσ1 hσtr hσpos hσfaith
  obtain ⟨f,hfΨ,hfextend⟩ := represented_embedding M L hL K N Ψ hΨ
  have hρf (b : N.toStarSubalgebra) : ρ b=(2*Fintype.card I:ℂ)*τ (f b) := by
    obtain ⟨a,rfl⟩ := Ψ.toEquiv.surjective b
    calc
      ρ (Ψ a)=σ a := hρ a
      _=(2*Fintype.card I:ℂ)*τ (a:M.toStarSubalgebra) := hσ a
      _=(2*Fintype.card I:ℂ)*τ (f (Ψ a)) :=
        congrArg (fun t : M.toStarSubalgebra => (2*Fintype.card I:ℂ)*τ t) (hfΨ a).symm
  have hNnormal := normal_positive_of_zero_extension M K N f hfextend τ hnormal ρ
    (2*Fintype.card I:ℝ) (by positivity) (fun b => by
      simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hρf b)
  let Φ := Φ₀.trans (MatrixFrame.mapCoefficients Ψ)
  refine ⟨V₀,V₁,U,L,hL,N,Φ,ρ,hN,hNnormal,hρ1,hρtr,hρfaith,hK,
    hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hLE,hAL,htL,hEFone,hq₀,hq₁,hZ,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a i j
    change extend K (Ψ (Φ₀ a i j):K →L[ℂ] K)=_
    rw [hΨ]
    exact congrArg (fun t : M.toStarSubalgebra => (t:H →L[ℂ] H)) (hΦ₀ a i j)
  · change MatrixFrame.mapCoefficients Ψ (Φ₀ ((P 0-P 1)⁺))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hA).trans
      (MatrixFrame.mapCoefficients_scalar_blocks Ψ _)
  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 4))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hB).trans
      (MatrixFrame.mapCoefficients_digit_blocks Ψ _)
  · intro a
    change τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Ψ (Φ₀ a i i)))
    simp only [hρ]
    exact htrace a

  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 0))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hpc).trans
      (MatrixFrame.mapCoefficients_scalar_matrix Ψ _)
  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 1))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hqc).trans
      (MatrixFrame.mapCoefficients_scalar_matrix Ψ _)

  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 2))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hpc₂).trans
      (MatrixFrame.mapCoefficients_scalar_matrix Ψ _)

  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 3))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hqc₂).trans
      (MatrixFrame.mapCoefficients_scalar_matrix Ψ _)

  · change MatrixFrame.mapCoefficients Ψ (Φ₀ (P 5))=_
    exact (congrArg (MatrixFrame.mapCoefficients Ψ) hzc).trans
      (MatrixFrame.mapCoefficients_scalar_matrix Ψ _)

end SynchronousBinary.ProjectionDifference
