import SynchronousBinary.Eight.Clocks.MatchedClockTransition
import SynchronousBinary.Eight.Clocks.ClockOrbitResolution

/-! Raw six-projection moments force a full cyclic eigenprojection resolution.
The matrix-coordinate identification itself is a subsequent construction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_resolution (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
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
      P 4=∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0 := by
  letI : Nonempty I := ⟨i₀⟩
  letI : Nonempty (Fin (Fintype.card I)) := ⟨⟨0,Fintype.card_pos⟩⟩
  let A₀ := (P 0-P 1)⁺
  let X := (P 2-P 3)⁺
  let Y := (P 0-P 1)⁻
  let E := support M A₀
  let F := support M Y
  obtain ⟨_,hXE,hBE,hc,hrecA,hEF,htEF,V₀,V₁,U,L,hi₀,hf₀,hY₀,hq₀,hi₁,hf₁,hY₁,hq₁,hU,hUi,hUf,hUE,hAU,
      hL,hLE,hAL,htL,hZ⟩ := matched_clock_transition M hfactor τ htr hf P hP x π e r hr
        (fun i => (hx i).le) hx1 hrec i₀ h₀ hmatch
  let xn : ℕ → ℝ := fun n => x ((π.symm^n) i₀)
  let en : ℕ → Bool := fun n => e ((π.symm^n) i₀)
  have hscalar (n : ℕ) : xn (n+1)=2*xn n-r*(if en n then 1 else 0) := by
    dsimp [xn,en]
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact hrec _
  have hxn0 : xn 0=1 := by simpa only [xn,pow_zero,Equiv.Perm.one_apply] using h₀
  have hinj : Function.Injective (fun n : Fin (Fintype.card I) => xn n) :=
    fun _ _ he => hcycle (hlevels he)
  have hE : IsStarProjection E := support_isProjection M A₀
  have hF : IsStarProjection F := support_isProjection M Y
  have hA : IsSelfAdjoint A₀ := (CFC.posPart_nonneg _).isSelfAdjoint
  obtain ⟨hQ,horth,hsum,hEFone⟩ := ClockDynamics.clock_orbit_resolution (I := Fin (Fintype.card I))
    τ htr hf hτ E F (P 4) A₀ X U L hE hF hEF htEF (hP 4) hBE hA (CFC.posPart_nonneg _) hXE hc
    hUi hUf hUE hAU r hr hrecA xn en (fun n => hx _) (fun n => hx1 _) hscalar hxn0
    hL hLE hAL (by simpa only [Fintype.card_fin] using htL) Fin.val hinj
  simp only [Fintype.card_fin] at hQ
  change P 1*(E+F)=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) at hq₀
  change P 3*(E+F)=pairColumn E X V₁*star (pairColumn E X V₁) at hq₁
  rw [hEFone,mul_one] at hq₀ hq₁
  refine ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,hQ,horth,hsum,hEFone,?_,?_⟩
  · have hAE : A₀*E=A₀ := by
      have hEA : E*A₀=A₀ := support_mul M A₀
      simpa only [star_mul,hE.isSelfAdjoint.star_eq,hA.star_eq] using congrArg star hEA
    calc
      A₀=A₀*E := hAE.symm
      _=A₀*(∑ n : Fin (Fintype.card I), U^(n:ℕ)*L*star (U^(n:ℕ))) := by rw [hsum]
      _=_ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => (hQ n).2.2.1)
  · have hBE' : P 4*E=P 4 := ((hP 4).le_iff_mul_eq_left hE).mp hBE
    calc
      P 4=P 4*E := hBE'.symm
      _=P 4*(∑ n : Fin (Fintype.card I), U^(n:ℕ)*L*star (U^(n:ℕ))) := by rw [hsum]
      _=_ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => (hQ n).2.2.2.1)

end SynchronousBinary.ProjectionDifference
