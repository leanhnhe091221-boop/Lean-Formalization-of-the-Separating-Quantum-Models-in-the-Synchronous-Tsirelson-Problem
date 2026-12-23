import SynchronousBinary.Shared.Projections.AmplifiedTracialPairing
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-! The complete POVM/projection-block construction of Lemma eight-blocks. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace SynchronousBinary
open Matrix
open scoped ComplexOrder
variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The range projection of the column of positive square roots. -/
def povmBlockProjection (T : I → A) : Matrix I I A :=
  fun j l => CFC.sqrt (T j)*CFC.sqrt (T l)

omit [Fintype I] [DecidableEq I] in
lemma povmBlockProjection_diagonal (T : I → A) (hT : ∀ j, 0 ≤ T j) (j : I) :
    povmBlockProjection T j j=T j := CFC.sqrt_mul_sqrt_self _ (hT j)

omit [DecidableEq I] in
lemma povmBlockProjection_isProjection (T : I → A) (hT : ∀ j, 0 ≤ T j)
    (hs : ∑ j, T j=1) : IsStarProjection (povmBlockProjection T) := by
  constructor
  · change povmBlockProjection T*povmBlockProjection T=povmBlockProjection T
    ext j l
    simp only [Matrix.mul_apply,povmBlockProjection]
    calc
      (∑ k, CFC.sqrt (T j)*CFC.sqrt (T k)*(CFC.sqrt (T k)*CFC.sqrt (T l))) =
          ∑ k, CFC.sqrt (T j)*T k*CFC.sqrt (T l) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_assoc,← mul_assoc (CFC.sqrt (T k)),CFC.sqrt_mul_sqrt_self _ (hT k)]
        exact (mul_assoc _ _ _).symm
      _ = CFC.sqrt (T j)*CFC.sqrt (T l) := by
        rw [← Finset.sum_mul,← Finset.mul_sum,hs,mul_one]
  · change (povmBlockProjection T)ᴴ=povmBlockProjection T
    ext j l
    simp only [Matrix.conjTranspose_apply,povmBlockProjection,star_mul,
      (CFC.sqrt_nonneg (T j)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (T l)).isSelfAdjoint.star_eq]

omit [DecidableEq I] in
lemma povmBlockProjection_trace (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (T : I → A) (hT : ∀ j, 0 ≤ T j) (hs : ∑ j, T j=1) :
    (∑ j, τ (povmBlockProjection T j j))=1 := by
  simp only [povmBlockProjection_diagonal T hT,← map_sum,hs,hτ]

omit [Fintype I] [DecidableEq I] in
lemma povmBlockProjection_pairing (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (T : I → A) (hT : ∀ j, 0 ≤ T j) (j l : I) :
    τ (star (povmBlockProjection T j l)*povmBlockProjection T j l)=τ (T j*T l) := by
  simp only [povmBlockProjection,star_mul,(CFC.sqrt_nonneg (T j)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (T l)).isSelfAdjoint.star_eq]
  calc
    τ (CFC.sqrt (T l)*CFC.sqrt (T j)*(CFC.sqrt (T j)*CFC.sqrt (T l))) =
        τ (CFC.sqrt (T l)*(T j*CFC.sqrt (T l))) := by
      rw [mul_assoc,← mul_assoc (CFC.sqrt (T j)),CFC.sqrt_mul_sqrt_self _ (hT j)]
    _ = τ ((T j*CFC.sqrt (T l))*CFC.sqrt (T l)) := htr _ _
    _ = τ (T j*T l) := by rw [mul_assoc,CFC.sqrt_mul_sqrt_self _ (hT l)]

lemma positive_trace_twoNorm_sq (τ : A →ₚ[ℂ] ℂ) (a : A) :
    (Real.sqrt (τ (star a*a)).re)^2=(τ (star a*a)).re :=
  Real.sq_sqrt (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1

theorem povm_projection_blocks (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (T : I → A)
    (hT : ∀ j, 0 ≤ T j) (hs : ∑ j, T j=1) :
    ∃ G : Matrix I I A, IsStarProjection G ∧ (∑ j, τ (G j j))=1 ∧
      ∀ j l, τ (star (G j l)*G j l)=τ (T j*T l) ∧
        (Real.sqrt (τ (star (G j l)*G j l)).re)^2=(τ (T j*T l)).re := by
  refine ⟨povmBlockProjection T,povmBlockProjection_isProjection T hT hs,
    povmBlockProjection_trace τ hτ T hT hs,fun j l => ?_⟩
  exact ⟨povmBlockProjection_pairing τ htr T hT j l,
    (positive_trace_twoNorm_sq τ _).trans (congrArg Complex.re (povmBlockProjection_pairing τ htr T hT j l))⟩

theorem projection_blocks_corner_povm (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (G : Matrix I I A)
    (hG : IsStarProjection G) (ht : (∑ j, τ (G j j))=1) :
    ∃ C : I → Matrix I I A,
      (∀ j, C j=G*Matrix.single j j 1*G) ∧
      (∀ j, (C j).PosSemidef ∧ G*C j=C j ∧ C j*G=C j) ∧
      (∑ j, C j)=G ∧
      (∀ j l, (∑ i, τ ((C j*C l) i i))=τ (star (G j l)*G j l)) ∧
      (∑ j, ∑ l, (Real.sqrt (τ (star (G j l)*G j l)).re)^2)=1 := by
  let C := fun j => G*Matrix.single j j 1*G
  refine ⟨C,fun _ => rfl,?_,?_,?_,?_⟩
  · intro j
    refine ⟨projection_coordinate_positive G hG j,?_,?_⟩
    · dsimp [C]
      simp only [← Matrix.mul_assoc,hG.isIdempotentElem.eq]
    · dsimp [C]
      simp only [Matrix.mul_assoc,hG.isIdempotentElem.eq]
  · dsimp [C]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,coordinate_projection_sum,Matrix.mul_one,hG.isIdempotentElem.eq]
  · intro j l
    dsimp [C]
    have hpair := (amplified_corner_pairing τ.toLinearMap.toAddMonoidHom htr G
      (Matrix.single j j 1) (Matrix.single l l 1) hG.isIdempotentElem.eq).trans
      (coordinate_trace_pairing τ.toLinearMap.toAddMonoidHom G j l)
    change (∑ i, τ ((C j*C l) i i)) =
      τ (G j l*G l j) at hpair
    rw [hpair]
    have he : G l j=star (G j l) := by
      have hg : Gᴴ=G := hG.isSelfAdjoint
      exact (congrFun (congrFun hg l) j).symm
    rw [he,htr]
  · simp only [positive_trace_twoNorm_sq]
    have he := congrArg Complex.re ((projection_blocks_total τ.toLinearMap.toAddMonoidHom G hG).trans ht)
    simpa only [Complex.re_sum,Complex.one_re,LinearMap.toAddMonoidHom_coe,
      PositiveLinearMap.coe_toLinearMap] using he


end SynchronousBinary
