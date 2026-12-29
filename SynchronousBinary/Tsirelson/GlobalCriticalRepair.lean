import SynchronousBinary.Tsirelson.RigidTraceFinal
import SynchronousBinary.Tsirelson.ContrastPhysical

/-! Lemma 12.2. Transport to the fixed reference orbit.
The translated element P − R + P₀ has projection defect bounded by
twice ‖R − P₀‖ times ‖P − R‖₂. Rounding its square avoids choosing
separate physical unitaries for the four moving projections. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

abbrev two (x : B) := ‖τ.toPreGNS x‖

lemma two_add (x y : B) : two τ (x+y) ≤ two τ x + two τ y := by
  unfold two
  rw [map_add]
  exact norm_add_le _ _

lemma two_sub (x y : B) : two τ (x-y) ≤ two τ x + two τ y := by
  unfold two
  rw [map_sub]
  exact norm_sub_le _ _

lemma two_tri (x y z : B) : two τ (x-z) ≤ two τ (x-y) + two τ (y-z) := by
  simpa only [sub_add_sub_cancel] using two_add τ (x-y) (y-z)

lemma two_symm (x y : B) : two τ (x-y) = two τ (y-x) := by
  simp only [two,map_sub,norm_sub_rev (τ.toPreGNS x) (τ.toPreGNS y)]

lemma two_sum {ι : Type*} [Fintype ι] (X : ι → B) :
    two τ (∑ i, X i) ≤ ∑ i, two τ (X i) := by
  unfold two
  rw [map_sum]
  exact norm_sum_le _ _

lemma translated_defect (hτ : Repairable τ) {P R A : B}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (ha : IsStarProjection A)
    {δ : ℝ} (hb : ‖R-A‖ ≤ δ) :
    two τ ((P-R+A)*(P-R+A) - (P-R+A)) ≤ 2*δ * two τ (P-R) := by
  have he : (P-R+A)*(P-R+A) - (P-R+A) = (A-R)*(P-R) + (P-R)*(A-R) := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,hp.isIdempotentElem.eq,
      hr.isIdempotentElem.eq,ha.isIdempotentElem.eq]
    abel
  have hb' : ‖A-R‖ ≤ δ := by rwa [norm_sub_rev]
  rw [he,two_mul,add_mul]
  apply (two_add τ _ _).trans
  exact add_le_add ((traceTwoNorm_mul_left τ _ _).trans
    (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))
    ((preGNS_norm_mul_right τ hτ.cyclic _ _).trans
      (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))

theorem round_self_adjoint [Nontrivial B] (hτ : Repairable τ)
    {X : B} (hx : IsSelfAdjoint X) (hb : ‖X‖ ≤ 3) :
    ∃ T : B, IsStarProjection T ∧ two τ (X-T) ≤ 25 * two τ (X*X-X) := by
  have hpos : 0 ≤ X * X := by simpa only [hx.star_eq] using star_mul_self_nonneg X
  obtain ⟨T,hT,ht⟩ := hτ.round _ hpos
  have he : X*X*(X*X) - X*X = X * (X*X-X) * (X+1) := by noncomm_ring
  have h₁ : ‖X+1‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h₂ : two τ (X*X*(X*X) - X*X) ≤ 4 * (3 * two τ (X*X-X)) := by
    rw [he]
    apply (preGNS_norm_mul_right τ hτ.cyclic _ _).trans
    apply mul_le_mul h₁ _ (norm_nonneg _) (by norm_num)
    exact (traceTwoNorm_mul_left τ _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  refine ⟨T,hT,(two_tri τ X (X*X) T).trans ?_⟩
  rw [two_symm τ X (X*X)]
  change two τ (X*X-T) ≤ 2*two τ (X*X*(X*X) - X*X) at ht
  linarith only [ht,h₂]

theorem translate_round [Nontrivial B] (hτ : Repairable τ) {P R A : B}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (ha : IsStarProjection A)
    {δ : ℝ} (hb : ‖R-A‖ ≤ δ) :
    ∃ T : B, IsStarProjection T ∧ two τ (P-R+A-T) ≤ 50*δ * two τ (P-R) := by
  have hn : ‖P-R+A‖ ≤ 3 := by
    apply (norm_add_le _ _).trans
    linarith [norm_sub_le P R, hp.norm_le _,hr.norm_le _,ha.norm_le _]
  obtain ⟨T,ht,he⟩ := round_self_adjoint τ hτ
    ((hp.isSelfAdjoint.sub hr.isSelfAdjoint).add ha.isSelfAdjoint) hn
  exact ⟨T,ht,by linarith only [he,translated_defect τ hτ hp hr ha hb]⟩

end SynchronousBinary.Tsirelson.GlobalCritical
