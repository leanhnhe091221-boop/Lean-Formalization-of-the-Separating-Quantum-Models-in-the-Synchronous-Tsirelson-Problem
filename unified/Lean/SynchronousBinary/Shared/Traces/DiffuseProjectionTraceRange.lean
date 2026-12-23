import SynchronousBinary.Shared.Traces.DiffuseSmallProjections
import Mathlib.Order.Zorn

/-! Every intermediate trace is attained by a subprojection in a diffuse von Neumann algebra
with a positive functional normal on projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma add_subprojection (M : VonNeumannAlgebra H) (P Q R : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hQP : Q≤P) (hRQ : R≤P-Q) : IsStarProjection (Q+R) ∧ Q+R≤P ∧ Q≤Q+R := by
  have hmul : (P-Q)*R=R := by
    have h := congrArg star (projection_mul_of_le M R (P-Q) hR (projection_sub M P Q hP hQ hQP) hRQ)
    simpa only [star_mul,star_sub,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq,hR.isSelfAdjoint.star_eq] using h
  have hzero : Q*R=0 := by
    conv_lhs => rw [← hmul]
    rw [← mul_assoc,mul_sub,projection_mul_of_le M Q P hQ hP hQP,hQ.isIdempotentElem.eq,sub_self,zero_mul]
  refine ⟨hQ.add hR hzero,?_,le_add_of_nonneg_right (projection_nonneg M R hR)⟩
  have h := add_le_add_left hRQ Q
  convert h using 1 <;> abel

set_option maxHeartbeats 1000000 in
theorem exists_subprojection_trace (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hdiff : Diffuse M) (hnormal : NormalOnProjections M τ)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P)
    (t : ℝ) (ht : 0≤t) (htP : t≤(τ P).re) :
    ∃ Q : M.toStarSubalgebra, IsStarProjection Q ∧ Q≤P ∧ (τ Q).re=t := by
  let S : Set (Projection M) := {Q | Q.val≤P ∧ (τ Q.val).re≤t}
  let Z : Projection M := ⟨0,IsStarProjection.zero _⟩
  have hZ : Z∈S := ⟨projection_nonneg M P hP,by simpa [Z] using ht⟩
  obtain ⟨Q,hQS,hmax⟩ := zorn_le₀ S (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with he | hne
    · exact ⟨Z,hZ,by simp [he]⟩
    · refine ⟨join M c,⟨?_,?_⟩,fun R hR => le_join M c R hR⟩
      · exact join_le M c ⟨P,hP⟩ (fun R hR => (hc hR).1)
      · apply (hnormal c hne hchain.directedOn).2
        rintro a ⟨R,hR,rfl⟩
        exact (hc hR).2)
  refine ⟨Q.val,Q.property,hQS.1,le_antisymm hQS.2 ?_⟩
  by_contra h
  have hgap : 0<t-(τ Q.val).re := sub_pos.mpr (lt_of_not_ge h)
  have hdiffP : P-Q.val≠0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [heq] at htP
    linarith
  obtain ⟨R,hR,hRQ,hR0,hRt⟩ := exists_small_subprojection M τ hdiff (P-Q.val)
    (projection_sub M P Q.val hP Q.property hQS.1) hdiffP _ hgap
  obtain ⟨hs,hsP,hQs⟩ := add_subprojection M P Q.val R hP Q.property hR hQS.1 hRQ
  have hsS : (⟨Q.val+R,hs⟩ : Projection M)∈S := by
    refine ⟨hsP,?_⟩
    change (τ (Q.val+R)).re≤t
    rw [map_add,Complex.add_re]
    linarith
  have hback : Q.val+R≤Q.val := hmax hsS hQs
  have he : Q.val+R=Q.val := le_antisymm hback hQs
  exact hR0 (add_left_cancel (he.trans (add_zero Q.val).symm))

lemma projection_trace_eq_real (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P) : τ P=((τ P).re : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (τ.map_nonneg (projection_nonneg M P hP))).2.symm

theorem exists_projection_between (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hdiff : Diffuse M) (hnormal : NormalOnProjections M τ)
    (R D : M.toStarSubalgebra) (hR : IsStarProjection R) (hD : IsStarProjection D) (hRD : R≤D)
    (t : ℝ) (hlo : (τ R).re≤t) (hhi : t≤(τ D).re) :
    ∃ E : M.toStarSubalgebra, IsStarProjection E ∧ R≤E ∧ E≤D ∧ τ E=(t : ℂ) := by
  have hsub := projection_sub M D R hD hR hRD
  obtain ⟨Q,hQ,hQR,hQt⟩ := exists_subprojection_trace M τ hdiff hnormal (D-R) hsub
    (t-(τ R).re) (sub_nonneg.mpr hlo) (by rw [map_sub,Complex.sub_re]; linarith)
  obtain ⟨he,heD,hRe⟩ := add_subprojection M D R Q hD hR hQ hRD hQR
  refine ⟨R+Q,he,hRe,heD,?_⟩
  rw [projection_trace_eq_real M τ (R+Q) he,map_add,Complex.add_re,hQt]
  congr 1
  ring

end SynchronousBinary.VonNeumannProjection
