import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Star.StarProjection

/-! The unnormalized amplified trace over a possibly noncommutative tracial ring. -/
namespace SynchronousBinary
open Matrix
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A]

omit [DecidableEq I] in
lemma amplified_trace_cyclic (τ : A →+ ℂ) (hτ : ∀ a b, τ (a*b)=τ (b*a))
    (X Y : Matrix I I A) :
    (∑ i, τ ((X*Y) i i)) = ∑ i, τ ((Y*X) i i) := by
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact hτ _ _

lemma amplified_corner_pairing (τ : A →+ ℂ) (hτ : ∀ a b, τ (a*b)=τ (b*a))
    (G E F : Matrix I I A) (hG : G*G=G) :
    (∑ i, τ (((G*E*G)*(G*F*G)) i i)) = ∑ i, τ ((E*G*F*G) i i) := by
  have he : (G*E*G)*(G*F*G)=G*(E*G*F*G) := by
    calc
      _ = G*(E*(G*G)*F*G) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hG]
  rw [he,amplified_trace_cyclic τ hτ]
  congr 1
  ext i
  congr 2
  simp only [Matrix.mul_assoc,hG]

lemma coordinate_projection_sum :
    (∑ j : I, Matrix.single j j (1 : A)) = 1 := by
  ext i k
  by_cases h : i=k
  · subst k
    simp [Matrix.sum_apply,Matrix.single]
  · have hn (j : I) : ¬(j=i ∧ j=k) := fun hj => h (hj.1.symm.trans hj.2)
    simp [Matrix.sum_apply,Matrix.single,h,hn]

lemma coordinate_trace_pairing (τ : A →+ ℂ) (G : Matrix I I A) (j l : I) :
    (∑ i : I, τ (((Matrix.single j j 1 : Matrix I I A)*G*(Matrix.single l l 1 : Matrix I I A)*G : Matrix I I A) i i)) =
      τ (G j l*G l j) := by
  simp [Matrix.mul_apply,Matrix.single,ite_and,apply_ite]

variable [StarRing A]

lemma projection_coordinate_positive [PartialOrder A] [StarOrderedRing A]
    (G : Matrix I I A) (hG : IsStarProjection G) (j : I) :
    (G*Matrix.single j j 1*G).PosSemidef := by
  have he : (G*Matrix.single j j 1)*(G*Matrix.single j j 1)ᴴ =
      G*Matrix.single j j 1*G := by
    rw [Matrix.conjTranspose_mul]
    have hg : Gᴴ=G := hG.isSelfAdjoint
    rw [hg]
    simp only [Matrix.conjTranspose_single,star_one]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc G,Matrix.single_mul_single_same]
    simp
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose _

omit [DecidableEq I] in
lemma projection_blocks_total (τ : A →+ ℂ) (G : Matrix I I A)
    (hG : IsStarProjection G) :
    (∑ j, ∑ l, τ (star (G j l)*G j l)) = ∑ j, τ (G j j) := by
  have hg : Gᴴ*G=G := by
    rw [show Gᴴ=G from hG.isSelfAdjoint]
    exact hG.isIdempotentElem.eq
  conv_rhs => rw [← hg]
  simp only [Matrix.mul_apply,map_sum,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

end SynchronousBinary
