import SynchronousBinary.Four.Approximation.FourCStarTrace

/-! Relating a maximum of the ten-coordinate functional to each unitary
variation used in the stationary word-growth argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.FourGraded

theorem fourObjective_update {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (i : Fin 4)
    (Q : A) (hQ : Q*Q=Q) (htrace : τ Q=τ (P i)) :
    fourObjective b a (fun j k => τ (Function.update P i Q j*Function.update P i Q k)) -
      fourObjective b a (fun j k => τ (P j*P k)) =
      τ ((Q-P i)*(∑ j, sixWeights a i j • P j)) := by
  have hQP (j) := htr (P j) Q
  fin_cases i <;>
    simp [fourObjective,edgeMoments,sixWeights,Fin.sum_univ_succ,
      hP,hQ,htrace,mul_add,sub_mul,hQP,
      htr (P 0) (P 1),htr (P 0) (P 2),htr (P 0) (P 3),
      htr (P 1) (P 2),htr (P 1) (P 3),htr (P 2) (P 3)] <;> ring

theorem unitary_conjugate_projection {A : Type*} [Ring A] [StarRing A]
    (P : A) (hP : IsStarProjection P) (u : unitary A) :
    IsStarProjection ((u : A)*P*star (u : A)) := by
  constructor
  · change (u : A)*P*star (u : A)*((u : A)*P*star (u : A)) = _
    calc
      _ = (u : A)*(P*(star (u : A)*(u : A))*P)*star (u : A) := by noncomm_ring
      _ = (u : A)*P*star (u : A) := by
        rw [Unitary.coe_star_mul_self]
        have hPP : P*P=P := hP.isIdempotentElem
        simp [hPP]
  · simp [IsSelfAdjoint,star_mul,hP.isSelfAdjoint.star_eq,mul_assoc]

theorem trace_unitary_conjugate {A : Type*} [Ring A] [StarRing A]
    (τ : A →+ ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (P : A) (u : unitary A) : τ ((u : A)*P*star (u : A))=τ P := by
  rw [htr,← mul_assoc,Unitary.coe_star_mul_self,one_mul]

theorem objective_maximum_local {A : Type*} [CStarAlgebra A]
    (τ : A →L[ℝ] ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ)
    (hmax : ∀ Q : Fin 4 → A, (∀ j, IsStarProjection (Q j)) →
      fourObjective b a (fun j k => τ (Q j*Q k)) ≤
        fourObjective b a (fun j k => τ (P j*P k))) :
    ∀ i (u : unitary A),
      τ ((u : A)*P i*star (u : A)*(∑ j, sixWeights a i j • P j)) ≤
        τ (P i*(∑ j, sixWeights a i j • P j)) := by
  intro i u
  let Q := (u : A)*P i*star (u : A)
  have hQ : IsStarProjection Q := unitary_conjugate_projection (P i) (hP i) u
  have htuple : ∀ j, IsStarProjection (Function.update P i Q j) := by
    intro j
    by_cases h : j=i
    · subst j; simpa using hQ
    · simpa [Function.update_of_ne h] using hP j
  have h := hmax (Function.update P i Q) htuple
  have he := fourObjective_update τ.toLinearMap htr P
    (fun j => (hP j).isIdempotentElem) b a i Q hQ.isIdempotentElem
    (trace_unitary_conjugate τ.toLinearMap.toAddHom htr (P i) u)
  simp only [sub_mul,map_sub] at he
  simp only [ContinuousLinearMap.coe_coe] at he
  change τ (Q*(∑ j, sixWeights a i j • P j)) ≤ _
  apply sub_nonpos.mp
  rw [← he]
  exact sub_nonpos.mpr h

theorem objective_maximum_subexponential_growth {A : Type*}
    [CStarAlgebra A] [Nontrivial A]
    (τ : A →L[ℝ] ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ Q : Fin 4 → A, (∀ j, IsStarProjection (Q j)) →
      fourObjective b a (fun j k => τ (Q j*Q k)) ≤
        fourObjective b a (fun j k => τ (P j*P k))) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) :=
  generic_unitary_maximum_subexponential_growth τ htr hfaith P hP a ha
    (objective_maximum_local τ htr P hP b a hmax)

open scoped ComplexOrder in
theorem cstar_objective_maximum_subexponential_growth {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ Q : Fin 4 → A, (∀ j, IsStarProjection (Q j)) →
      fourObjective b a (fun j k => (τ (Q j*Q k)).re) ≤
        fourObjective b a (fun j k => (τ (P j*P k)).re)) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) := by
  have : Nontrivial A := ⟨⟨1,0,fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hτ.symm.trans ((congrArg τ h).trans (map_zero τ)))⟩⟩
  exact objective_maximum_subexponential_growth (realTrace τ)
    (fun x y => by simp [htr x y]) (realTrace_faithful τ hfaith) P hP b a ha hmax

end SynchronousBinary.FourGraded
