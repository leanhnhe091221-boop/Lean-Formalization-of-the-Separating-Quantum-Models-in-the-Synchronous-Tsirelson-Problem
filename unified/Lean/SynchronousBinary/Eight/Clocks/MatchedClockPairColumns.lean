import SynchronousBinary.Eight.Clocks.MatchedClockResolution
import SynchronousBinary.Eight.Compression.PairSpectralColumns

/-! Full first-pair scalar column expansions from raw six-projection moments,
retaining the same clock orbit and both pairings for subsequent coordinate identification. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_pair_columns (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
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
    ∃ V₀ V₁ U L : M.toStarSubalgebra,
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let Q := fun n : Fin (Fintype.card I) => U^(n:ℕ)*L*star (U^(n:ℕ))
      (∀ n, IsStarProjection (Q n) ∧ Q n≤E ∧
        A₀*Q n=x ((π.symm^(n:ℕ)) i₀) • Q n ∧
        P 4*Q n=(if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
        τ (Q n)=1/(2*Fintype.card I:ℂ)) ∧
      (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ n, Q n)=E ∧ E+F=1 ∧
      A₀=∑ n : Fin (Fintype.card I), x ((π.symm^(n:ℕ)) i₀) • Q n ∧
      P 4=(∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      P 0=∑ i, (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i)) ∧
      P 1=∑ i, (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i)) := by
  let A₀ := (P 0-P 1)⁺
  let E := support M A₀
  obtain ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,
      hQ,horth,hsum,hEFone,hAexp,hBexp⟩ := matched_clock_resolution M hfactor τ htr hf hτ
        P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch
  have hE : IsStarProjection E := support_isProjection M A₀
  have hA : 0≤A₀ := CFC.posPart_nonneg _
  have hAE : A₀≤E := positive_part_le_support M (P 0) (P 1) (hP 0) (hP 1)
  obtain ⟨_,_,_,hSE,_,hCE,_⟩ := column_roots E A₀ hE hA hAE
  have hJE : pairColumn E A₀ V₀*E=pairColumn E A₀ V₀ := by
    dsimp [pairColumn]
    rw [smul_mul_assoc,add_mul,hSE,mul_assoc,hCE]
  have hpq : P 0-P 1=A₀-V₀*A₀*star V₀ := by
    rw [hY₀]
    exact (CFC.posPart_sub_negPart (P 0-P 1) ((hP 0).isSelfAdjoint.sub (hP 1).isSelfAdjoint)).symm
  have hpair := pair_spectral_columns (P 0) (P 1) E A₀ V₀ hE hA hAE
    (fun i : Fin (Fintype.card I) => U^(i:ℕ)*L*star (U^(i:ℕ)))
    (fun i => (hQ i).1) (fun i => (hQ i).2.1)
    (fun i => x ((π.symm^(i:ℕ)) i₀)) (fun i => (hx _).le) (fun i => hx1 _)
    (fun i => (hQ i).2.2.1) hsum hAexp hJE hq₀ hpq
  exact ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,
    hQ,horth,hsum,hEFone,hAexp,hBexp,hpair⟩

end SynchronousBinary.ProjectionDifference
