import SynchronousBinary.Eight.Clocks.ClockMatrixFrame

/-! A complete finite unitary orbit closes at the projection level. The return
partial isometry itself is deliberately not asserted to equal the seed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem unitary_orbit_return (k : ℕ) (E U L : A) (hUf : U*star U=1)
    (hUE : Commute U E)
    (hsum : (∑ i : Fin k, U^(i:ℕ)*L*star (U^(i:ℕ)))=E) :
    U^k*L*star (U^k)=L := by
  let Q := fun n : ℕ => U^n*L*star (U^n)
  have hshift (n : ℕ) : U*Q n*star U=Q (n+1) := by
    simp only [Q,pow_succ',star_mul]
    noncomm_ring
  have hs : (∑ i : Fin k, Q (i:ℕ))=E := hsum
  have ht : (∑ i : Fin k, Q ((i:ℕ)+1))=E := by
    simp only [←hshift,←Finset.mul_sum,←Finset.sum_mul,hs]
    rw [hUE.eq,mul_assoc,hUf,mul_one]
  rw [Fin.sum_univ_eq_sum_range] at hs
  rw [Fin.sum_univ_eq_sum_range (fun n => Q (n+1)) k] at ht
  have he : (∑ n ∈ Finset.range k, Q n)+Q k=
      (∑ n ∈ Finset.range k, Q (n+1))+Q 0 :=
    (Finset.sum_range_succ Q k).symm.trans (Finset.sum_range_succ' Q k)
  rw [hs,ht] at he
  simpa only [Q,pow_zero,one_mul,mul_one,star_one] using add_left_cancel he

theorem transition_column (E F U V₀ V₁ : A) (hE : IsStarProjection E)
    (hi₀ : star V₀*V₀=E) (hf₀ : V₀*star V₀=F)
    (hi₁ : star V₁*V₁=E) (hf₁ : V₁*star V₁=F)
    (hU : U=star V₀*V₁+(1-E)) : V₀*U=V₁ := by
  have hV₀E : V₀*E=V₀ := by
    rw [←hi₀]
    exact ProjectionDifference.triple_of_initial_projection V₀ (hi₀.symm ▸ hE)
  have hV₁E : V₁*E=V₁ := by
    rw [←hi₁]
    exact ProjectionDifference.triple_of_initial_projection V₁ (hi₁.symm ▸ hE)
  have hFV₁ : F*V₁=V₁ := by rw [←hf₁,mul_assoc,hi₁,hV₁E]
  rw [hU,mul_add,←mul_assoc,hf₀,hFV₁,mul_sub,mul_one,hV₀E,sub_self,add_zero]

end SynchronousBinary.ClockDynamics
