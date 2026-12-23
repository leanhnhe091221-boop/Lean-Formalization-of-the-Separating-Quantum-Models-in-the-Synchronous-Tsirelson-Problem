import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart
import SynchronousBinary.Eight.Clocks.ClockScalarSquareTraces
import SynchronousBinary.Eight.Clocks.MatchedTracialSquares

/-! Pairwise matching with the five actual scalar clock projections forces the
common negative part and all three linear reconstruction identities. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_negative_part (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 5 → A) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 0≤r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j)) :
    (P 0-P 1)⁻=(P 2-P 3)⁻ ∧
    (P 0-P 1)⁻= -((2:ℂ) • (P 0-P 1)-(P 2-P 3)-(r:ℂ) • P 4) ∧
    (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 ∧
    (P 0-P 1)⁺=(P 2-P 3)-(P 0-P 1)+(r:ℂ) • P 4 ∧
    (P 0-P 1)⁻=(P 0-P 1)⁺-(P 0-P 1) := by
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
  have hquadratic := matched_quadratic_traces τ.toLinearMap
    (ClockScalar.traceLinearMap (I:=I)) P Q hmatch
  have hm₀ : τ ((P 0-P 1)*(P 0-P 1))=
      ClockScalar.trace ((Q 0-Q 1)*(Q 0-Q 1)) := by
    simpa [ClockScalar.traceLinearMap,Fin.sum_univ_succ,sub_eq_add_neg] using hquadratic ![1,-1,0,0,0]
  have hm₁ : τ ((P 2-P 3)*(P 2-P 3))=
      ClockScalar.trace ((Q 2-Q 3)*(Q 2-Q 3)) := by
    simpa [ClockScalar.traceLinearMap,Fin.sum_univ_succ,sub_eq_add_neg] using hquadratic ![0,0,1,-1,0]
  let U := (2:ℂ) • (P 0-P 1)-(P 2-P 3)-(r:ℂ) • P 4
  have hmU : τ (U*U)=ClockScalar.trace (ClockScalar.Y x*ClockScalar.Y x) := by
    have h : τ (U*U)=ClockScalar.trace
        (((2:ℂ) • (Q 0-Q 1)-(Q 2-Q 3)-(r:ℂ) • Q 4)*
          ((2:ℂ) • (Q 0-Q 1)-(Q 2-Q 3)-(r:ℂ) • Q 4)) := by
      have h := hquadratic ![2,-2,-1,1,-(r:ℂ)]
      have hp : (∑ i : Fin 5, ![2,-2,-1,1,-(r:ℂ)] i • P i)=U := by
        simp [Fin.sum_univ_succ]
        dsimp [U]
        module
      have hq : (∑ i : Fin 5, ![2,-2,-1,1,-(r:ℂ)] i • Q i)=
          (2:ℂ) • (Q 0-Q 1)-(Q 2-Q 3)-(r:ℂ) • Q 4 := by
        simp [Fin.sum_univ_succ]
        module
      rw [hp,hq] at h
      simpa [ClockScalar.traceLinearMap] using h
    change τ (U*U)=ClockScalar.trace
      (((2:ℂ) • (ClockScalar.p x (Equiv.refl I)-ClockScalar.q x (Equiv.refl I))-
        (ClockScalar.p x π-ClockScalar.q x π)-(r:ℂ) • ClockScalar.B e)*
      ((2:ℂ) • (ClockScalar.p x (Equiv.refl I)-ClockScalar.q x (Equiv.refl I))-
        (ClockScalar.p x π-ClockScalar.q x π)-(r:ℂ) • ClockScalar.B e)) at h
    rw [ClockScalar.clock_linear_negative x π e r hx hx1 hrec,neg_mul,mul_neg,neg_neg] at h
    exact h
  have hn₀ : τ ((P 0-P 1)⁻*(P 0-P 1)⁻)=τ (U*U) := by
    rw [(square_trace_balance τ htr _ _ (hP 0) (hP 1) hpq₀).2,hm₀,hmU]
    change (1/2:ℂ)*ClockScalar.trace
      ((ClockScalar.p x (Equiv.refl I)-ClockScalar.q x (Equiv.refl I))*
        (ClockScalar.p x (Equiv.refl I)-ClockScalar.q x (Equiv.refl I)))=_
    rw [ClockScalar.difference_square_trace x _ hx hx1]
    ring
  have hn₁ : τ ((P 2-P 3)⁻*(P 2-P 3)⁻)=τ (U*U) := by
    rw [(square_trace_balance τ htr _ _ (hP 2) (hP 3) hpq₁).2,hm₁,hmU]
    change (1/2:ℂ)*ClockScalar.trace ((ClockScalar.p x π-ClockScalar.q x π)*(ClockScalar.p x π-ClockScalar.q x π))=_
    rw [ClockScalar.difference_square_trace x π hx hx1]
    ring
  obtain ⟨heN,heU,heA⟩ := common_negative_part_of_square_traces τ htr hf
    (P 0-P 1) (P 2-P 3) (P 4) ((hP 0).isSelfAdjoint.sub (hP 1).isSelfAdjoint)
    ((hP 2).isSelfAdjoint.sub (hP 3).isSelfAdjoint) (hP 4).nonneg r hr hn₀ hn₁
  have hH := (hP 0).isSelfAdjoint.sub (hP 1).isSelfAdjoint
  have hpos : (P 0-P 1)⁺=(P 0-P 1)+(P 0-P 1)⁻ := by
    nth_rw 2 [← CFC.posPart_sub_negPart (P 0-P 1) hH]
    abel
  refine ⟨heN,heU,heA,?_,?_⟩
  · rw [hpos,heU]
    module
  · rw [hpos]
    abel

end SynchronousBinary.ProjectionDifference
