import SynchronousBinary.Eight.Clocks.ClockSixMomentTransfer
import SynchronousBinary.Eight.Clocks.MatchedClockCommon
import SynchronousBinary.Shared.Projections.ProjectionDifferenceSupportBounds
import SynchronousBinary.Shared.Projections.ProjectionPairColumnDecomposition
import SynchronousBinary.Eight.Clocks.ClockColumnEndpoint

/-! The complete spectral-endpoint lemma from raw six-projection moment matching. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor OperatorSupport
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_endpoint_with_column (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M X
    let F := support M Y
    Commute (P 4) X ∧
      ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*X*star V=Y ∧
        let J := pairColumn E X V
        P 3*(E+F)=J*star J ∧
        ∃ R : M.toStarSubalgebra, IsStarProjection R ∧ P 5=J*P 4*star J+R ∧
          (J*P 4*star J)*R=0 ∧ τ R=1/(2*Fintype.card I:ℂ) ∧
          R≤1-support M (1-Y) := by
  let X := (P 2-P 3)⁺
  let Y := (P 0-P 1)⁻
  let E := support M X
  let F := support M Y
  let P₅ : Fin 5 → M.toStarSubalgebra := fun i => P i.castSucc
  have hP₅ : ∀ i, IsStarProjection (P₅ i) := fun i => hP i.castSucc
  have hm₅ (i j : Fin 5) : τ (P₅ i*P₅ j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j) := by
    simpa only [P₅,ClockScalar.allSix_castSucc] using hmatch i.castSucc j.castSucc
  obtain ⟨hN,hrecA,hA₀,hY,E₀,F₀,hE₀,hF₀,hEs₀,hEs₁,hFs,hEF,hEt,hBE⟩ :=
    matched_clock_common M τ htr hf P₅ hP₅ x π e r (lt_trans zero_lt_one hr) hx hx1 hrec hm₅
  change (P 0-P 1)⁻=(P 2-P 3)⁻ at hN
  change (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 at hrecA
  change (P 0-P 1)⁺=(P 2-P 3)-(P 0-P 1)+(r:ℂ) • P 4 at hA₀
  change (P 0-P 1)⁻=(P 0-P 1)⁺-(P 0-P 1) at hY
  change P 4≤E₀ at hBE
  have hE₀eq : E₀=support M (P 0-P 1)⁺ := Subtype.ext hEs₀
  have hE₁eq : E₀=E := Subtype.ext hEs₁
  have hF₀eq : F₀=F := Subtype.ext hFs
  rw [hE₁eq,hF₀eq] at hEF
  rw [hE₁eq] at hBE
  have hE : IsStarProjection E := support_isProjection M X
  have hF : IsStarProjection F := support_isProjection M Y
  have hXpos : 0≤X := CFC.posPart_nonneg _
  have hXE : X≤E := positive_part_le_support M (P 2) (P 3) (hP 2) (hP 3)
  have hA₀E : (P 0-P 1)⁺≤E := by
    calc
      _≤support M (P 0-P 1)⁺ := positive_part_le_support M (P 0) (P 1) (hP 0) (hP 1)
      _=E := hE₀eq.symm.trans hE₁eq
  have hgap : X+r • P 4≤(2:ℝ) • E := by
    have hrA : X=(2:ℝ) • (P 0-P 1)⁺-r • P 4 := by
      simpa only [Complex.coe_smul,two_smul] using hrecA
    rw [hrA,sub_add_cancel]
    exact smul_le_smul_of_nonneg_left hA₀E (by norm_num)
  obtain ⟨hpq,hZq,hZB,htZ,hwZ⟩ := matched_clock_endpoint_data τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch
  have hXlin : (2:ℂ) • (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4=X := by
    change _=(P 2-P 3)⁺
    rw [hrecA,hA₀]
    module
  have hYlin : (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4=Y := by
    change _=(P 0-P 1)⁻
    rw [hY,hA₀]
    module
  rw [hXlin,hYlin] at hwZ
  obtain ⟨V,hVi,hVf,hVN,_,_,_,hqC,_,_⟩ := equal_trace_pair_column M hfactor τ htr hf
    (P 2) (P 3) (hP 2) (hP 3) hpq
  change star V*V=E at hVi
  change V*star V=support M (P 2-P 3)⁻ at hVf
  rw [←hN] at hVf
  change V*X*star V=(P 2-P 3)⁻ at hVN
  rw [←hN] at hVN
  change P 3*(E+support M (P 2-P 3)⁻)=pairColumn E X V*star (pairColumn E X V) at hqC
  rw [←hN] at hqC
  obtain ⟨hc,R,hR,hZR,horth,htR,hbound⟩ := clock_column_spectral_endpoint M τ htr hf
    E F X V (P 3) (P 4) (P 5) hE hF hEF hXpos hXE hVi hVf
    (hP 3) (hP 4) (hP 5) hBE hZq hZB hqC r hr hgap
    (1/(2*Fintype.card I:ℂ)) htZ (by rw [hVN]; exact hwZ)
  rw [hVN] at hbound
  exact ⟨hc,V,hVi,hVf,hVN,hqC,R,hR,hZR,horth,htR,hbound⟩

theorem matched_clock_endpoint (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M X
    let F := support M Y
    Commute (P 4) X ∧
      ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*X*star V=Y ∧
        let J := pairColumn E X V
        ∃ R : M.toStarSubalgebra, IsStarProjection R ∧ P 5=J*P 4*star J+R ∧
          (J*P 4*star J)*R=0 ∧ τ R=1/(2*Fintype.card I:ℂ) ∧
          R≤1-support M (1-Y) := by
  obtain ⟨hc,V,hi,hfinal,hconj,_,R,hR,hZR,horth,htR,hbound⟩ :=
    matched_clock_endpoint_with_column M hfactor τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch
  exact ⟨hc,V,hi,hfinal,hconj,R,hR,hZR,horth,htR,hbound⟩

end SynchronousBinary.ProjectionDifference
