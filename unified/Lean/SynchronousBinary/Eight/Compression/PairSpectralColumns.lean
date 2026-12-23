import SynchronousBinary.Shared.Projections.SpectralProjectionSqrt
import SynchronousBinary.Shared.Projections.ProjectionPairColumnDefinitions
import SynchronousBinary.Eight.Clocks.Clock

/-! Full scalar column expansions of a projection pair along actual spectral
projections of its positive difference. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma normalized_sqrt (t : ℝ) : Real.sqrt (1/2)*Real.sqrt t=Real.sqrt (t/2) := by
  rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤1/2)]
  congr 1
  ring

theorem pair_column_on_eigenprojection (E X V Q : A) (hE : IsStarProjection E)
    (hX : 0≤X) (hXE : X≤E) (hQ : IsStarProjection Q) (hQE : Q≤E)
    (x : ℝ) (hx : 0≤x) (hx1 : x≤1) (hXQ : X*Q=x • Q) :
    pairColumn E X V*Q=
      Real.sqrt ((1-x)/2) • Q+Real.sqrt ((1+x)/2) • (V*Q) := by
  have hEQ : E*Q=Q := (hQ.le_iff_mul_eq_right hE).mp hQE
  have hm : (E-X)*Q=(1-x) • Q := by rw [sub_mul,hEQ,hXQ]; module
  have hp : (E+X)*Q=(1+x) • Q := by rw [add_mul,hEQ,hXQ]; module
  have hS := sqrt_on_eigenprojection (E-X) Q (sub_nonneg.mpr hXE) hQ (1-x) (sub_nonneg.mpr hx1) hm
  have hC := sqrt_on_eigenprojection (E+X) Q (add_nonneg hE.nonneg hX) hQ (1+x) (by linarith) hp
  dsimp [pairColumn]
  rw [smul_mul_assoc,add_mul,mul_assoc,hS,hC,mul_smul_comm,smul_add,smul_smul,smul_smul,
    normalized_sqrt,normalized_sqrt]

lemma swapped_column_difference (Q V : A) (hQ : IsStarProjection Q) (a b : ℝ) :
    (a • Q+b • (V*Q))*star (a • Q+b • (V*Q))-
      (b • Q+a • (V*Q))*star (b • Q+a • (V*Q))=
      (a^2-b^2) • (Q-V*Q*star V) := by
  have hQQ := hQ.isIdempotentElem.eq
  have hVQQ : (V*Q)*Q=V*Q := by rw [mul_assoc,hQQ]
  have hQQV : Q*(Q*star V)=Q*star V := by rw [←mul_assoc,hQQ]
  have hVQQV : (V*Q)*(Q*star V)=V*Q*star V := by rw [←mul_assoc,hVQQ]
  simp only [star_add,star_smul,star_trivial,star_mul,hQ.isSelfAdjoint.star_eq,
    add_mul,mul_add,smul_mul_smul_comm,hQQ,hVQQ,hQQV,hVQQV]
  module

theorem pair_spectral_columns {I : Type*} [Fintype I]
    (p q E X V : A) (hE : IsStarProjection E) (hX : 0≤X) (hXE : X≤E)
    (Q : I → A) (hQ : ∀ i, IsStarProjection (Q i)) (hQE : ∀ i, Q i≤E)
    (x : I → ℝ) (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hXQ : ∀ i, X*Q i=x i • Q i) (hsum : (∑ i, Q i)=E) (hexp : X=∑ i, x i • Q i)
    (hJE : pairColumn E X V*E=pairColumn E X V)
    (hq : q=pairColumn E X V*star (pairColumn E X V)) (hpq : p-q=X-V*X*star V) :
    p=∑ i, (Real.sqrt ((1+x i)/2) • Q i+Real.sqrt ((1-x i)/2) • (V*Q i))*
        star (Real.sqrt ((1+x i)/2) • Q i+Real.sqrt ((1-x i)/2) • (V*Q i)) ∧
    q=∑ i, (Real.sqrt ((1-x i)/2) • Q i+Real.sqrt ((1+x i)/2) • (V*Q i))*
        star (Real.sqrt ((1-x i)/2) • Q i+Real.sqrt ((1+x i)/2) • (V*Q i)) := by
  let J := pairColumn E X V
  have hJQ (i : I) := pair_column_on_eigenprojection E X V (Q i) hE hX hXE (hQ i) (hQE i)
    (x i) (hx i) (hx1 i) (hXQ i)
  have hqsum : q=∑ i, (Real.sqrt ((1-x i)/2) • Q i+Real.sqrt ((1+x i)/2) • (V*Q i))*
      star (Real.sqrt ((1-x i)/2) • Q i+Real.sqrt ((1+x i)/2) • (V*Q i)) := by
    calc
      q=J*E*star J := by rw [hJE]; exact hq
      _=∑ i, J*Q i*star J := by rw [←hsum,Finset.mul_sum,Finset.sum_mul]
      _=∑ i, (J*Q i)*star (J*Q i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [star_mul,(hQ i).isSelfAdjoint.star_eq]
        symm
        calc
          _=J*(Q i*Q i)*star J := by noncomm_ring
          _=J*Q i*star J := by rw [(hQ i).isIdempotentElem.eq]
      _=_ := by simp only [J,hJQ]
  refine ⟨?_,hqsum⟩
  have hdiff (i : I) := swapped_column_difference (Q i) V (hQ i)
    (Real.sqrt ((1+x i)/2)) (Real.sqrt ((1-x i)/2))
  have hcoeff (i : I) : (Real.sqrt ((1+x i)/2))^2-(Real.sqrt ((1-x i)/2))^2=x i := by
    rw [(clock_sqrt_coefficients (x i) (hx i) (hx1 i)).1,(clock_sqrt_coefficients (x i) (hx i) (hx1 i)).2]
    ring
  have he := congrArg (fun f : I → A => ∑ i, f i) (funext hdiff)
  simp only [hcoeff,Finset.sum_sub_distrib,smul_sub] at he
  rw [←hqsum] at he
  have hVsum : (∑ i, x i • (V*Q i*star V))=V*X*star V := by
    rw [hexp,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,smul_mul_assoc]
  have he' : (∑ i, (Real.sqrt ((1+x i)/2) • Q i+Real.sqrt ((1-x i)/2) • (V*Q i))*
      star (Real.sqrt ((1+x i)/2) • Q i+Real.sqrt ((1-x i)/2) • (V*Q i)))-q=X-V*X*star V := by
    rw [←hexp,hVsum] at he
    exact he
  exact sub_left_inj.mp (hpq.trans he'.symm)

end SynchronousBinary.ProjectionDifference
