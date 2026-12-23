import SynchronousBinary.Shared.Analysis.CStarNormLift
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Continuous clipping to the positive unit interval, including naturality
under star homomorphisms. The domain need not carry a chosen order. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open scoped CStarAlgebra

def positiveUnitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

lemma positiveUnitClamp_continuous : Continuous positiveUnitClamp := by
  unfold positiveUnitClamp
  fun_prop

lemma positiveUnitClamp_nonneg (t : ℝ) : 0≤positiveUnitClamp t := le_max_left _ _

lemma positiveUnitClamp_norm_le (t : ℝ) : ‖positiveUnitClamp t‖≤1 := by
  rw [Real.norm_of_nonneg (positiveUnitClamp_nonneg t)]
  exact max_le zero_le_one (min_le_left _ _)

def cstarPositiveClamp {A : Type*} [CStarAlgebra A] (a : A) : A := cfc positiveUnitClamp a

lemma cstarPositiveClamp_norm_le {A : Type*} [CStarAlgebra A] (a : A) :
    ‖cstarPositiveClamp a‖≤1 := norm_cfc_le zero_le_one (fun t _ => positiveUnitClamp_norm_le t)

lemma map_cstarPositiveClamp {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) (ha : IsSelfAdjoint a) :
    φ (cstarPositiveClamp a)=cstarPositiveClamp (φ a) :=
  φ.map_cfc positiveUnitClamp a positiveUnitClamp_continuous.continuousOn
    (map_continuous φ) ha (ha.map φ)

lemma cstarPositiveClamp_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) : 0≤cstarPositiveClamp a :=
  cfc_nonneg (fun t _ => positiveUnitClamp_nonneg t)

lemma cstarPositiveClamp_eq_self {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) (ha : 0≤a) (ha1 : a≤1) :
    cstarPositiveClamp a=a := by
  change cfc positiveUnitClamp a=a
  calc
    cfc positiveUnitClamp a = cfc (fun t : ℝ => t) a := by
      apply cfc_congr
      intro t ht
      have h0 := spectrum_nonneg_of_nonneg ha ht
      have h1 := (CFC.le_one_iff (R := ℝ) a ha.isSelfAdjoint).mp ha1 t ht
      exact (congrArg (max 0) (min_eq_right h1)).trans (max_eq_right h0)
    _ = a := cfc_id' ℝ a ha.isSelfAdjoint

end SynchronousBinary.MatrixAnalysis
