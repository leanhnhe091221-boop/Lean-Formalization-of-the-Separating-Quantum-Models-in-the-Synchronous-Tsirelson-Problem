import SynchronousBinary.Shared.Projections.ProjectionBlockSplitting
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! Positive-part evaluation from actual projection corners and stability of their signs. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma corner_of_commutes (E X : A) (hE : IsStarProjection E) (hEX : E*X=X*E) :
    E*X*E=E*X := by
  rw [mul_assoc,←hEX,←mul_assoc,hE.isIdempotentElem.eq]

lemma positive_part_of_corners (E X : A) (hE : IsStarProjection E) (hEX : E*X=X*E)
    (hpos : 0≤E*X*E) (hneg : (1-E)*X*(1-E)≤0) : X⁺=E*X*E := by
  have hFX : (1-E)*X=X*(1-E) := by simpa only [sub_mul,mul_sub,one_mul,mul_one,hEX]
  have hsum : X=E*X*E-(-((1-E)*X*(1-E))) := by
    rw [sub_neg_eq_add,corner_of_commutes E X hE hEX,
      corner_of_commutes (1-E) X hE.one_sub hFX]
    noncomm_ring
  have hEF : E*(1-E)=0 := by rw [mul_sub,mul_one,hE.isIdempotentElem.eq,sub_self]
  have hz : (E*X*E)*(-((1-E)*X*(1-E)))=0 := by
    calc
      _= -(E*X*(E*(1-E))*X*(1-E)) := by noncomm_ring
      _=0 := by rw [hEF,mul_zero,zero_mul,zero_mul,neg_zero]
  exact (CFC.posPart_negPart_unique hsum hz hpos (neg_nonneg.mpr hneg)).1

lemma compression_norm_order (P W : A) (hP : IsStarProjection P) (hW : IsSelfAdjoint W) :
    (-‖W‖:ℝ) • P≤P*W*P ∧ P*W*P≤‖W‖ • P := by
  have hu := star_left_conjugate_le_conjugate hW.le_algebraMap_norm_self P
  have hl := star_left_conjugate_le_conjugate hW.neg_algebraMap_norm_le_self P
  constructor
  · simpa only [hP.isSelfAdjoint.star_eq,Algebra.algebraMap_eq_smul_one,mul_neg,neg_mul,
      mul_smul_comm,smul_mul_assoc,mul_one,hP.isIdempotentElem.eq,neg_smul] using hl
  · simpa only [hP.isSelfAdjoint.star_eq,Algebra.algebraMap_eq_smul_one,
      mul_smul_comm,smul_mul_assoc,mul_one,hP.isIdempotentElem.eq] using hu

theorem corner_signs_stable (E H W : A) (hE : IsStarProjection E)
    (hW : IsSelfAdjoint W) (δ : ℝ) (hWnorm : ‖W‖≤δ)
    (hpos : δ • E≤E*H*E) (hneg : (1-E)*H*(1-E)≤(-δ) • (1-E)) :
    0≤E*(H+W)*E ∧ (1-E)*(H+W)*(1-E)≤0 := by
  obtain ⟨hlo,_⟩ := compression_norm_order E W hE hW
  obtain ⟨_,hup⟩ := compression_norm_order (1-E) W hE.one_sub hW
  constructor
  · have h := add_le_add hpos hlo
    have hz : 0≤(δ-‖W‖) • E := smul_nonneg (sub_nonneg.mpr hWnorm) hE.nonneg
    rw [←add_smul,←sub_eq_add_neg] at h
    simpa only [mul_add,add_mul] using hz.trans h
  · have h := add_le_add hneg hup
    have hz : (-δ+‖W‖) • (1-E)≤0 := smul_nonpos_of_nonpos_of_nonneg
      (by linarith) hE.one_sub.nonneg
    rw [←add_smul] at h
    simpa only [mul_add,add_mul] using h.trans hz

end SynchronousBinary.FiniteSpectral
