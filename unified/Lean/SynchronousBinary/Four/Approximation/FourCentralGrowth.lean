import SynchronousBinary.Four.Approximation.FourCentralQuotient
import SynchronousBinary.Four.Approximation.FourRelationMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Restoring the powers of the central sum and bounding degree growth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
variable {K : Type*} [Field K]

theorem degreePart_appendLeft (w : List (Fin 4)) (k : ℕ) (p : FormalWords K) :
    degreePart (w.length+k) (appendLeft w p) = appendLeft w (degreePart k p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single v r =>
    by_cases h : v.length=k
    · simp [appendLeft,degreePart,Finsupp.filter_single_of_pos,h]
    · simp [appendLeft,degreePart,Finsupp.filter_single_of_neg,h]

def sumPrefix : FormalWords K →ₗ[K] FormalWords K := ∑ i : Fin 4, appendLeft [i]

theorem degreePart_sumPrefix (k : ℕ) (p : FormalWords K) :
    degreePart (k+1) (sumPrefix p) = sumPrefix (degreePart (K := K) k p) := by
  simp only [sumPrefix,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [List.length_singleton,Nat.add_comm] using degreePart_appendLeft [i] k p

theorem project_sumPrefix (p : FormalWords K) :
    project (equalCoefficients K) (sumPrefix p) = centralSum * project (equalCoefficients K) p := by
  simp only [sumPrefix,LinearMap.sum_apply,map_sum,project_appendLeft,
    centralSum,generator,Finset.sum_mul]

theorem sumPrefix_mem_homogeneous {k : ℕ} {p : FormalWords K}
    (hp : p ∈ homogeneousSpace K k) : sumPrefix p ∈ homogeneousSpace K (k+1) := by
  have he : degreePart (k+1) (sumPrefix p) = sumPrefix p := by
    rw [degreePart_sumPrefix,degreePart_on_homogeneous hp k,if_pos rfl]
  rw [← he]
  exact degreePart_mem _ _

theorem centralSum_mul_degree {k : ℕ} {x : QuadraticAlgebra (equalCoefficients K)}
    (hx : x ∈ universalDegree (equalCoefficients K) k) :
    centralSum * x ∈ universalDegree (equalCoefficients K) (k+1) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact Submodule.mem_map.mpr ⟨sumPrefix p,sumPrefix_mem_homogeneous hp,project_sumPrefix p⟩

def centralDegreeMap (k : ℕ) : universalDegree (equalCoefficients K) k →ₗ[K]
    universalDegree (equalCoefficients K) (k+1) :=
  (((LinearMap.mulLeft K centralSum).comp (universalDegree (equalCoefficients K) k).subtype).codRestrict
    (universalDegree (equalCoefficients K) (k+1))
      (fun x => centralSum_mul_degree x.property))

def quotientDegreeMap (k : ℕ) : universalDegree (equalCoefficients K) k →ₗ[K] ZeroSumAlgebra K :=
  zeroSumMap.toLinearMap.comp (universalDegree (equalCoefficients K) k).subtype

theorem quotientDegreeMap_range (k : ℕ) :
    LinearMap.range (quotientDegreeMap (K := K) k) = zeroSumDegree (K := K) k := by
  simp only [quotientDegreeMap,LinearMap.range_comp,Submodule.range_subtype,zeroSumDegree]

/-- Exactness is derived from homogeneous projection of representatives.
The kernel is not postulated as part of a grading structure. -/
theorem quotientDegreeMap_ker (k : ℕ) :
    LinearMap.ker (quotientDegreeMap (K := K) (k+1)) = LinearMap.range (centralDegreeMap (K := K) k) := by
  apply le_antisymm
  · intro x hx
    change zeroSumMap x.val=0 at hx
    obtain ⟨y,hy⟩ := (centralMap_eq_zero (K := K) centralSum centralSum_commute x.val).mp hx
    obtain ⟨p,hp,hpx⟩ := x.property
    obtain ⟨q,hqy⟩ := project_surjective (equalCoefficients K) y
    have hr : p-sumPrefix q ∈ allRelations (equalCoefficients K) := by
      apply (project_eq_zero _ _).mp
      rw [map_sub,project_sumPrefix,hqy,hy,hpx,sub_self]
    have hd := degreePart_allRelations (equalCoefficients K) (k+1)
      (Submodule.mem_map.mpr ⟨p-sumPrefix q,hr,rfl⟩)
    rw [map_sub,degreePart_on_homogeneous hp (k+1),if_pos rfl,degreePart_sumPrefix] at hd
    have hz := (project_eq_zero (equalCoefficients K) _).mpr
      (le_iSup (relationSpace (equalCoefficients K)) (k+1) hd)
    rw [map_sub,project_sumPrefix,hpx] at hz
    refine ⟨⟨project (equalCoefficients K) (degreePart k q), ?_⟩, ?_⟩
    · exact Submodule.mem_map.mpr ⟨degreePart k q,degreePart_mem k q,rfl⟩
    · apply Subtype.ext
      exact (sub_eq_zero.mp hz).symm
  · rintro _ ⟨x,rfl⟩
    change zeroSumMap (centralSum * x.val)=0
    rw [map_mul]
    change centralMap centralSum centralSum_commute centralSum * _ = 0
    rw [centralMap_self,zero_mul]

theorem universalDegree_succ_finrank_le (k : ℕ) :
    Module.finrank K (universalDegree (equalCoefficients K) (k+1)) ≤
      Module.finrank K (zeroSumDegree (K := K) (k+1)) +
        Module.finrank K (universalDegree (equalCoefficients K) k) := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (quotientDegreeMap (K := K) (k+1))
  rw [quotientDegreeMap_range,quotientDegreeMap_ker] at h
  rw [← h]
  exact Nat.add_le_add_left (LinearMap.finrank_range_le (centralDegreeMap (K := K) k)) _

/-- A polynomial bound sufficient for the subexponential-growth implication.
This deliberately does not assert the paper's sharper `(k+1)^2` estimate. -/
theorem equalWeight_degree_polynomial_bound (k : ℕ) :
    Module.finrank K (DegreeQuotient (equalCoefficients K) k) ≤ 8*(k+1)^3 := by
  rw [degreeQuotient_finrank_universal]
  induction k with
  | zero =>
    rw [← degreeQuotient_finrank_universal,degreeQuotient_low_degree _ 0 (by omega)]
    norm_num
  | succ k ih =>
    have h := (universalDegree_succ_finrank_le (K := K) k).trans
      (Nat.add_le_add (zeroSumDegree_finrank_le (K := K) (k+1)) ih)
    apply h.trans
    ring_nf
    omega

end SynchronousBinary.FourGraded
