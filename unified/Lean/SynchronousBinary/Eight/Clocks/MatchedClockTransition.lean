import SynchronousBinary.Eight.Clocks.MatchedClockEndpoint
import SynchronousBinary.Shared.Projections.ProjectionPairTransition
import SynchronousBinary.Shared.Projections.ProjectionPairEndpointPullback

/-! The unitary clock transition and an endpoint seed, constructed from raw moments. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_transition (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    A₀≤E ∧ X≤E ∧ P 4≤E ∧ Commute (P 4) X ∧ X=(2:ℝ) • A₀-r • P 4 ∧
      E*F=0 ∧ τ E=τ F ∧
      ∃ V₀ V₁ U L : M.toStarSubalgebra,
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        P 1*(E+F)=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        P 3*(E+F)=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧ Commute U E ∧ A₀*U=U*X ∧
        IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ := by
  let A₀ := (P 0-P 1)⁺
  let X := (P 2-P 3)⁺
  let Y := (P 0-P 1)⁻
  let E := support M A₀
  let F := support M Y
  let P₅ : Fin 5 → M.toStarSubalgebra := fun i => P i.castSucc
  have hP₅ : ∀ i, IsStarProjection (P₅ i) := fun i => hP i.castSucc
  have hm₅ (i j : Fin 5) : τ (P₅ i*P₅ j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j) := by
    simpa only [P₅,ClockScalar.allSix_castSucc] using hmatch i.castSucc j.castSucc
  obtain ⟨_,hrecA,_,_,E',F',_,_,hEs₀,hEs₁,hFs,hEF,hEt,hBE⟩ :=
    matched_clock_common M τ htr hf P₅ hP₅ x π e r (lt_trans zero_lt_one hr) hx hx1 hrec hm₅
  have hEE : E'=E := Subtype.ext hEs₀
  have hEX' : E'=support M X := Subtype.ext hEs₁
  have hFF : F'=F := Subtype.ext hFs
  have hEXeq : support M X=E := hEX'.symm.trans hEE
  change P 4≤E' at hBE
  rw [hEE] at hBE
  rw [hEE,hFF] at hEF hEt
  have hrecReal : X=(2:ℝ) • A₀-r • P 4 := by
    change (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 at hrecA
    simpa only [Complex.coe_smul,two_smul] using hrecA
  have hAE : A₀≤E := positive_part_le_support M (P 0) (P 1) (hP 0) (hP 1)
  have hXE : X≤E := hEXeq ▸ positive_part_le_support M (P 2) (P 3) (hP 2) (hP 3)
  have hE : IsStarProjection E := support_isProjection M A₀
  have hF : IsStarProjection F := support_isProjection M Y
  have hEA : E*A₀=A₀ := support_mul M A₀
  have hEX : E*X=X := by rw [←hEXeq]; exact support_mul M X
  obtain ⟨hc,V₁,hi₁,hf₁,hY₁,hq₁,R,hR,hZR,_,htR,hRb⟩ :=
    matched_clock_endpoint_with_column M hfactor τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch
  change star V₁*V₁=support M X at hi₁
  rw [hEXeq] at hi₁
  change V₁*star V₁=F at hf₁
  change V₁*X*star V₁=Y at hY₁
  change P 3*(support M X+F)=pairColumn (support M X) X V₁*star (pairColumn (support M X) X V₁) at hq₁
  rw [hEXeq] at hq₁
  change P 5=pairColumn (support M X) X V₁*P 4*star (pairColumn (support M X) X V₁)+R at hZR
  rw [hEXeq] at hZR
  have hQ := ClockScalar.allSix_projection x π e r hr hx hx1 hrec i₀ h₀
  have hd (i : Fin 6) : τ (P i)=ClockScalar.trace (ClockScalar.allSix x π e i₀ i) := by
    rw [←(hP i).isIdempotentElem.eq,hmatch]
    exact congrArg ClockScalar.trace (hQ i).isIdempotentElem.eq
  have hpq : τ (P 0)=τ (P 1) := (hd 0).trans
    ((ClockScalar.trace_pair_equal x (Equiv.refl I)).trans (hd 1).symm)
  obtain ⟨V₀,hi₀,hf₀,hY₀,_,_,_,hq₀,_,_⟩ :=
    equal_trace_pair_column M hfactor τ htr hf (P 0) (P 1) (hP 0) (hP 1) hpq
  change star V₀*V₀=E at hi₀
  change V₀*star V₀=F at hf₀
  change V₀*A₀*star V₀=Y at hY₀
  change P 1*(E+F)=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) at hq₀
  have hA : IsSelfAdjoint A₀ := (CFC.posPart_nonneg _).isSelfAdjoint
  have hX : IsSelfAdjoint X := (CFC.posPart_nonneg _).isSelfAdjoint
  let U := star V₀*V₁+(1-E)
  obtain ⟨hUi,hUf,hUE,_,hAU⟩ := pair_transition_unitary E F A₀ X Y V₀ V₁ hE hA hX hEA hEX
    hi₀ hf₀ hi₁ hf₁ hY₀ hY₁
  obtain ⟨hK,hchar⟩ := eigen_one_projection M Y (CFC.negPart_nonneg _).isSelfAdjoint
  have hYR : Y*R=R := (hchar R).mpr ((hR.le_iff_mul_eq_right hK).mp hRb)
  let L := star V₀*R*V₀
  obtain ⟨hL,hLE,hAL,htL,hVL⟩ := pair_endpoint_pullback τ htr E F A₀ Y V₀ R hE hF hEA hi₀ hf₀ hY₀ hR hYR
  refine ⟨hAE,hXE,hBE,hc,hrecReal,hEF,hEt,V₀,V₁,U,L,hi₀,hf₀,hY₀,hq₀,hi₁,hf₁,hY₁,hq₁,rfl,
    hUi,hUf,hUE,hAU,hL,hLE,hAL,htL.trans htR,?_⟩
  exact hZR.trans (congrArg (fun Z => pairColumn E X V₁*P 4*star (pairColumn E X V₁)+Z) hVL.symm)

end SynchronousBinary.ProjectionDifference
