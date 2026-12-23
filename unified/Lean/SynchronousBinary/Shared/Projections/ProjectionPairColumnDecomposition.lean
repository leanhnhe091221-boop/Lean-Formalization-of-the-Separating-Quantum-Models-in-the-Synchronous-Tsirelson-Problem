import SynchronousBinary.Shared.Projections.ProjectionPairColumn

/-! The actual column decomposition, constructed from an equal-trace projection pair. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem equal_trace_pair_column (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*D⁺*star V=D⁻ ∧
      let J := pairColumn E D⁺ V
      J*E=J ∧ (E+F)*J=J ∧ star J*J=E ∧
      q*(E+F)=J*star J ∧ star J*(D⁺+D⁻)*J=D⁺ ∧
      q*E=Real.sqrt (1/2) • (J*CFC.sqrt (E-D⁺)) := by
  let D := p-q
  let E := support M D⁺
  let F := support M D⁻
  have hE : IsStarProjection E := support_isProjection M D⁺
  have hF : IsStarProjection F := support_isProjection M D⁻
  have hX : IsSelfAdjoint D⁺ := (CFC.posPart_nonneg D).isSelfAdjoint
  have hD : IsSelfAdjoint D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  obtain ⟨_,hEF,_,_,_,hDC,hDE,_,V,hVi,hVf,hVN,hblock⟩ :=
    equal_trace_pair_decomposition M hfactor τ htr hfaith p q hp hq hpq
  change E*F=0 at hEF
  change D*(E+F)=D at hDC
  change D*E=D⁺ at hDE
  change star V*V=E at hVi
  change V*star V=F at hVf
  change V*D⁺*star V=D⁻ at hVN
  change (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) at hblock
  have hED : E*D=D⁺ := by
    simpa only [star_mul,hD.star_eq,hE.isSelfAdjoint.star_eq,hX.star_eq] using congrArg star hDE
  have hEX : E*D⁺=D⁺ := support_mul M D⁺
  have hXE : D⁺≤E := by
    have hD1 : D≤1 := (sub_le_self p hq.nonneg).trans hp.le_one
    have hh := star_left_conjugate_le_conjugate hD1 E
    simpa only [hE.isSelfAdjoint.star_eq,mul_one,hE.isIdempotentElem.eq,mul_assoc,hDE,hEX] using hh
  obtain ⟨hJE,hCJ,hJi,_,hJf,hJw,hJrange⟩ :=
    pair_column_identities E F D⁺ V hE hF hEF (CFC.posPart_nonneg D) hXE hVi hVf
  rw [hVN] at hJf hJw
  let J := pairColumn E D⁺ V
  have hqC : q*(E+F)=J*star J := by
    rw [hJf]
    calc
      _=(1/2:ℝ) • ((E+F)+(p+q-1)*(E+F)-D*(E+F)) := by dsimp [D]; simp only [add_mul,sub_mul,one_mul]; module
      _=(1/2:ℝ) • ((E+F)+(CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺))-D) := by rw [hblock,hDC]
      _=_ := by
        congr 1
        calc
          _=(E+F)+(CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺))-(D⁺-D⁻) :=
            congrArg (fun z => (E+F)+(CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺))-z)
              (CFC.posPart_sub_negPart D hD).symm
          _=_ := by abel
  refine ⟨V,hVi,hVf,hVN,hJE,hCJ,hJi,hqC,hJw,?_⟩
  have hFE : F*E=0 := by
    simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero]
      using congrArg star hEF
  have hCE : (E+F)*E=E := by rw [add_mul,hE.isIdempotentElem.eq,hFE,add_zero]
  calc
    q*E=q*(E+F)*E := by rw [mul_assoc,hCE]
    _=_ := by rw [hqC]; exact hJrange

end SynchronousBinary.ProjectionDifference
