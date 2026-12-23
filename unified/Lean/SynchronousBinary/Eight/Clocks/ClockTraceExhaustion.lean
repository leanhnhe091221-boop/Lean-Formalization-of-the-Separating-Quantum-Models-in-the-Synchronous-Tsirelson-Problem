import SynchronousBinary.Eight.Clocks.ClockEigenOrbit

/-! The normalized trace forces a full family of clock eigenspaces to exhaust the support. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
open scoped ComplexOrder
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]

theorem orthogonal_sum_projection (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i≠j → P i*P j=0) : IsStarProjection (∑ i, P i) := by
  classical
  have hrow (i : I) : ∑ j, P i*P j=P i := by
    calc
      _=P i*P i := Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm) (by simp)
      _=P i := (hP i).isIdempotentElem.eq
  constructor
  · show (∑ i, P i)*(∑ i, P i)=∑ i, P i
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,hrow]
  · show star (∑ i, P i)=∑ i, P i
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (hP i).isSelfAdjoint.star_eq)

theorem equal_trace_orthogonal_exhaustion [Nonempty I] (τ : A →ₚ[ℂ] ℂ)
    (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (E F : A) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (htEF : τ E=τ F)
    (P : I → A) (hP : ∀ i, IsStarProjection (P i)) (hPE : ∀ i, P i≤E)
    (horth : ∀ i j, i≠j → P i*P j=0)
    (htP : ∀ i, τ (P i)=1/(2*Fintype.card I:ℂ)) :
    (∑ i, P i)=E ∧ E+F=1 ∧ τ E=(1/2:ℂ) := by
  classical
  let S := ∑ i, P i
  have hS : IsStarProjection S := orthogonal_sum_projection P hP horth
  have hES : E*S=S := by
    dsimp [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ((hP i).le_iff_mul_eq_right hE).mp (hPE i))
  have hSE : S≤E := (hS.le_iff_mul_eq_right hE).mpr hES
  have htS : τ S=(1/2:ℂ) := by
    dsimp [S]
    rw [map_sum]
    simp only [htP,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hk : (Fintype.card I:ℂ)≠0 := by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := I)))
    field_simp
  have hsum : IsStarProjection (E+F) := hE.add hF hEF
  have hlow := (Complex.le_def.mp (τ.monotone hSE)).1
  have hupp := (Complex.le_def.mp (τ.monotone hsum.le_one)).1
  change (τ S).re≤(τ E).re at hlow
  change (τ (E+F)).re≤(τ 1).re at hupp
  rw [htS] at hlow
  rw [map_add,←htEF,hτ] at hupp
  have hre : (τ E).re=(1/2:ℝ) := by
    norm_num at hlow hupp
    linarith
  have htE : τ E=(1/2:ℂ) := by
    apply Complex.ext
    · simpa using hre
    · have hi := (Complex.nonneg_iff.mp (τ.map_nonneg hE.nonneg)).2
      simpa using hi.symm
  have hdiff : IsStarProjection (E-S) := hS.sub_of_mul_eq_left hE
    ((hS.le_iff_mul_eq_left hE).mp hSE)
  have hzero : E-S=0 := hf _ (by
    rw [hdiff.isSelfAdjoint.star_eq,hdiff.isIdempotentElem.eq,map_sub,htE,htS,sub_self])
  have hrest : 1-(E+F)=0 := hf _ (by
    rw [hsum.one_sub.isSelfAdjoint.star_eq,hsum.one_sub.isIdempotentElem.eq,map_sub,map_add,hτ,←htEF,htE]
    norm_num)
  exact ⟨(sub_eq_zero.mp hzero).symm,(sub_eq_zero.mp hrest).symm,htE⟩

end SynchronousBinary.ClockDynamics
