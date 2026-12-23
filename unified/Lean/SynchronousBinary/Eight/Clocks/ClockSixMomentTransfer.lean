import SynchronousBinary.Eight.Clocks.ClockSixMomentDefinitions
import SynchronousBinary.Eight.Clocks.ClockScalarSquareTraces
import SynchronousBinary.Shared.Projections.ProjectionTraceIdentities

/-! Transfer of the clock endpoint's containment and trace identities from the
raw pairwise moments of the six measured projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma allSix_castSucc (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) (i : Fin 5) :
    allSix x π e i₀ i.castSucc=firstFive x π e i := by
  fin_cases i <;> rfl

theorem allSix_projection (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hr : 1<r) (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1) : ∀ i, IsStarProjection (allSix x π e i₀ i) := by
  intro i
  fin_cases i
  · exact p_projection x _ hx hx1
  · exact q_projection x _ hx hx1
  · exact p_projection x π hx hx1
  · exact q_projection x π hx hx1
  · exact B_projection e
  · exact Z_projection x π e hx hx1 i₀ h₀ (endpoint_digit x π e r hr hx1 hrec i₀ h₀)

theorem clock_linear_parts (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) :
    (2:ℂ) • (p x π-q x π)-(2:ℂ) • (p x (Equiv.refl I)-q x (Equiv.refl I))+(r:ℂ) • B e=A x π ∧
    (p x π-q x π)-(2:ℂ) • (p x (Equiv.refl I)-q x (Equiv.refl I))+(r:ℂ) • B e=Y x := by
  rw [difference x π hx hx1,difference x _ hx hx1,recurrence x π e r hrec]
  constructor <;> module

end ClockScalar

namespace ProjectionDifference
open scoped ComplexOrder CStarAlgebra
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_endpoint_data (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → A) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let X := (2:ℂ) • (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
    let Y := (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
    τ (P 2)=τ (P 3) ∧ P 5≤P 3 ∧ (P 3-P 5)*P 4=0 ∧
      τ (P 5)=τ (P 4)+1/(2*Fintype.card I:ℂ) ∧
      τ (P 5*(X+Y))=τ (P 4*X)+1/(2*Fintype.card I:ℂ) := by
  let Q := ClockScalar.allSix x π e i₀
  let σ := ClockScalar.traceLinearMap (I := I)
  let X := (2:ℂ) • (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
  let Y := (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
  let XQ := (2:ℂ) • (Q 2-Q 3)-(2:ℂ) • (Q 0-Q 1)+(r:ℂ) • Q 4
  let YQ := (Q 2-Q 3)-(2:ℂ) • (Q 0-Q 1)+(r:ℂ) • Q 4
  have hm (i j : Fin 6) : τ (P i*P j)=σ (Q i*Q j) := hmatch i j
  have hQ := ClockScalar.allSix_projection x π e r hr hx hx1 hrec i₀ h₀
  have hd (i : Fin 6) : τ (P i)=σ (Q i) := by
    rw [←(hP i).isIdempotentElem.eq,hm]
    exact congrArg σ (hQ i).isIdempotentElem.eq
  have hpq : τ (P 2)=τ (P 3) := (hd 2).trans
    ((ClockScalar.trace_pair_equal x π).trans (hd 3).symm)
  have hzq : P 5≤P 3 := by
    have hz : (1-P 3)*P 5=0 := OperatorTrace.projection_pair_zero_of_faithful
      τ.toLinearMap.toAddMonoidHom htr hf _ _ (hP 3).one_sub (hP 5) (by
        change τ ((1-P 3)*P 5)=0
        rw [sub_mul,one_mul,map_sub,hd 5,hm]
        change σ (ClockScalar.Z x π e i₀)-σ (ClockScalar.q x π*ClockScalar.Z x π e i₀)=0
        rw [ClockScalar.qZ x π e hx hx1 i₀ h₀,sub_self])
    rw [sub_mul,one_mul,sub_eq_zero] at hz
    exact ((hP 5).le_iff_mul_eq_right (hP 3)).mpr hz.symm
  have hdiff : IsStarProjection (P 3-P 5) := (hP 5).sub_of_mul_eq_left (hP 3)
    (((hP 5).le_iff_mul_eq_left (hP 3)).mp hzq)
  have hzero : (P 3-P 5)*P 4=0 := OperatorTrace.projection_pair_zero_of_faithful
    τ.toLinearMap.toAddMonoidHom htr hf _ _ hdiff (hP 4) (by
      change τ ((P 3-P 5)*P 4)=0
      rw [sub_mul,map_sub,htr (P 3),htr (P 5),hm,hm]
      change σ (ClockScalar.B e*ClockScalar.q x π)-σ (ClockScalar.B e*ClockScalar.Z x π e i₀)=0
      rw [ClockScalar.BZ,sub_self])
  have ht : τ (P 5)=τ (P 4)+1/(2*Fintype.card I:ℂ) := by
    rw [hd 5,hd 4]
    exact ClockScalar.trace_Z x π e hx hx1 i₀
  have hXQ : XQ=ClockScalar.A x π := (ClockScalar.clock_linear_parts x π e r hx hx1 hrec).1
  have hYQ : YQ=ClockScalar.Y x := (ClockScalar.clock_linear_parts x π e r hx hx1 hrec).2
  have hlinX (i : Fin 6) : τ (P i*X)=σ (Q i*XQ) := by
    change τ (P i*((2:ℂ) • (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4))=
      σ (Q i*((2:ℂ) • (Q 2-Q 3)-(2:ℂ) • (Q 0-Q 1)+(r:ℂ) • Q 4))
    simp only [mul_add,mul_sub,mul_smul_comm,map_add,map_sub,map_smul,hm]
  have hlinY (i : Fin 6) : τ (P i*Y)=σ (Q i*YQ) := by
    change τ (P i*((P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4))=
      σ (Q i*((Q 2-Q 3)-(2:ℂ) • (Q 0-Q 1)+(r:ℂ) • Q 4))
    simp only [mul_add,mul_sub,mul_smul_comm,map_add,map_sub,map_smul,hm]
  refine ⟨hpq,hzq,hzero,ht,?_⟩
  change τ (P 5*(X+Y))=τ (P 4*X)+_
  rw [mul_add,map_add,hlinX,hlinY,hlinX,←map_add,←mul_add,hXQ,hYQ]
  exact ClockScalar.trace_Z_levels x π e hx hx1 i₀ h₀

end ProjectionDifference
end SynchronousBinary
