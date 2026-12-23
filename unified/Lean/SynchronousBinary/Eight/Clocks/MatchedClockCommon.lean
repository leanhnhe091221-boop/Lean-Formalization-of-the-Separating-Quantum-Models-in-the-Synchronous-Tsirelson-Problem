import SynchronousBinary.Eight.Clocks.MatchedClockNegativePart
import SynchronousBinary.Shared.Projections.ProjectionSupportTrace

/-! The full common-negative-part lemma, including equal supports, orthogonality,
equal support traces and B <= E, from actual pairwise clock moment matching. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder OperatorSupport
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_common (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 5 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 0<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j)) :
    (P 0-P 1)⁻=(P 2-P 3)⁻ ∧
    (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 ∧
    (P 0-P 1)⁺=(P 2-P 3)-(P 0-P 1)+(r:ℂ) • P 4 ∧
    (P 0-P 1)⁻=(P 0-P 1)⁺-(P 0-P 1) ∧
    ∃ E F : M.toStarSubalgebra, IsStarProjection E ∧ IsStarProjection F ∧
      (E : H →L[ℂ] H)=leftSupport (((P 0-P 1)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      (E : H →L[ℂ] H)=leftSupport (((P 2-P 3)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      (F : H →L[ℂ] H)=leftSupport (((P 0-P 1)⁻ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      E*F=0 ∧ τ E=τ F ∧ P 4≤E := by
  obtain ⟨hN,_,hA,hA₀,hY⟩ := matched_clock_negative_part τ htr hf P hP x π e r hr.le hx hx1 hrec hmatch
  refine ⟨hN,hA,hA₀,hY,?_⟩
  let A₀ := (P 0-P 1)⁺
  let A₁ := (P 2-P 3)⁺
  let N := (P 0-P 1)⁻
  let E₀ := support M A₀
  let E₁ := support M A₁
  let F := support M N
  have hE₀ : IsStarProjection E₀ := support_isProjection M A₀
  have hE₁ : IsStarProjection E₁ := support_isProjection M A₁
  have hF : IsStarProjection F := support_isProjection M N
  have hpos₀ : 0≤A₀ := CFC.posPart_nonneg _
  have hpos₁ : 0≤A₁ := CFC.posPart_nonneg _
  have hrB : 0≤(r:ℂ) • P 4 := by
    simpa only [Complex.coe_smul] using smul_nonneg hr.le (hP 4).nonneg
  have hAle : A₁≤(2:ℂ) • A₀ := by
    change (P 2-P 3)⁺≤(2:ℂ) • (P 0-P 1)⁺
    rw [hA]
    exact sub_le_self _ hrB
  have hBle : (r:ℂ) • P 4≤(2:ℂ) • A₀ := by
    apply sub_nonneg.mp
    rw [←hA]
    exact hpos₁
  have hE₂ : E₀*((2:ℂ) • A₀)=(2:ℂ) • A₀ := by
    rw [mul_smul_comm,support_mul]
  have hEA₁ : E₀*A₁=A₁ := by
    apply Subtype.ext
    exact supported_of_nonneg_le (A₁ : H →L[ℂ] H) (((2:ℂ) • A₀ : M.toStarSubalgebra) : H →L[ℂ] H)
      (E₀ : H →L[ℂ] H) hpos₁ hAle (hE₀.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hE₂)
  have hEle : E₁≤E₀ := leftSupport_minimal (A₁ : H →L[ℂ] H) (E₀ : H →L[ℂ] H)
    (hE₀.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hEA₁)
  let Q := ClockScalar.firstFive x π e
  have hQ : ∀ i, IsStarProjection (Q i) := by
    intro i
    fin_cases i
    · exact ClockScalar.p_projection x _ hx hx1
    · exact ClockScalar.q_projection x _ hx hx1
    · exact ClockScalar.p_projection x π hx hx1
    · exact ClockScalar.q_projection x π hx hx1
    · exact ClockScalar.B_projection e
  have hdiag (i : Fin 5) : τ (P i)=ClockScalar.trace (Q i) := by
    rw [←(hP i).isIdempotentElem.eq,hmatch]
    exact congrArg ClockScalar.trace (hQ i).isIdempotentElem.eq
  have hpq₀ : τ (P 0)=τ (P 1) := (hdiag 0).trans
    ((ClockScalar.trace_pair_equal x (Equiv.refl I)).trans (hdiag 1).symm)
  have hpq₁ : τ (P 2)=τ (P 3) := (hdiag 2).trans
    ((ClockScalar.trace_pair_equal x π).trans (hdiag 3).symm)
  have ht₀ : τ E₀=τ F := by
    have ht := support_trace_difference M τ htr (P 0) (P 1) (hP 0) (hP 1)
    rw [hpq₀,sub_self,sub_eq_zero] at ht
    exact ht
  have ht₁ : τ E₁=τ F := by
    have ht := support_trace_difference M τ htr (P 2) (P 3) (hP 2) (hP 3)
    rw [hpq₁,sub_self,sub_eq_zero,←hN] at ht
    exact ht
  have hEeq : E₀=E₁ := by
    have hm : E₁*E₀=E₁ := (hE₁.le_iff_mul_eq_left hE₀).mp hEle
    have hd := hE₁.sub_of_mul_eq_left hE₀ hm
    have hz : E₀-E₁=0 := hf _ (by
      rw [hd.isSelfAdjoint.star_eq,hd.isIdempotentElem.eq,map_sub,ht₀,ht₁,sub_self])
    exact sub_eq_zero.mp hz
  have horth : E₀*F=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal (A₀ : H →L[ℂ] H) (N : H →L[ℂ] H)
      (hpos₀.isSelfAdjoint.map M.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart (P 0-P 1)))
  have hErB : E₀*((r:ℂ) • P 4)=(r:ℂ) • P 4 := by
    apply Subtype.ext
    exact supported_of_nonneg_le (((r:ℂ) • P 4 : M.toStarSubalgebra) : H →L[ℂ] H)
      (((2:ℂ) • A₀ : M.toStarSubalgebra) : H →L[ℂ] H) (E₀ : H →L[ℂ] H)
      hrB hBle (hE₀.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hE₂)
  have hEB : E₀*P 4=P 4 := by
    rw [mul_smul_comm] at hErB
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))) hErB
  refine ⟨E₀,F,hE₀,hF,rfl,?_,rfl,horth,ht₀,( (hP 4).le_iff_mul_eq_right hE₀).mpr hEB⟩
  exact congrArg Subtype.val hEeq

end SynchronousBinary.ProjectionDifference
