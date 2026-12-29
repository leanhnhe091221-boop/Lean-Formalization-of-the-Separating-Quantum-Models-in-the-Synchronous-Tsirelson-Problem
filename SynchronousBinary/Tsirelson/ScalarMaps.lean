import SynchronousBinary.Tsirelson.ScalarAmplify

/-! ## Transporting frames and projections through corners -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

variable {I J A B : Type*} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)]
section
variable [Ring A] [StarRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]
  [Ring B] [StarRing B] [Algebra ℝ B] [Algebra ℂ B] [IsScalarTower ℝ ℂ B]

lemma real_smul (φ : A →⋆ₙₐ[ℂ] B) (r : ℝ) (x : A) : φ (r • x) = r • φ x := by
  rw [← @IsScalarTower.algebraMap_smul ℝ ℂ,map_smul,IsScalarTower.algebraMap_smul]

variable (F : Frame c H η A) (φ : A →⋆ₙₐ[ℂ] B)

def Frame.map : Frame c H η B where
  hc := F.hc
  hH := F.hH
  hη := F.hη
  p := φ F.p
  e := φ F.e
  ep := ⟨by rw [IsIdempotentElem,← map_mul,F.ep.isIdempotentElem.eq],
    by rw [IsSelfAdjoint,← map_star,F.ep.isSelfAdjoint.star_eq]⟩
  pp := ⟨by rw [IsIdempotentElem,← map_mul,F.pp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint,← map_star,F.pp.isSelfAdjoint.star_eq]⟩
  V w := φ (F.V w)
  root := by rw [F.root]
  left w := by rw [← map_mul,F.left]
  right w := by rw [← map_mul,F.right]
  past w h := by rw [F.past w h,map_zero]
  copy w h := by rw [← map_star,← map_mul,F.copy w h]
  orth w v h ne := by rw [← map_star,← map_mul,F.orth w v h ne,map_zero]
  total := by simpa only [map_add,map_sum,map_mul,map_star] using congrArg φ F.total
  trace_top := by simpa only [map_sum,map_mul,map_star,real_smul] using congrArg φ F.trace_top

lemma Frame.map_Q (u v : TopWord c H) : (F.map φ).Q u v = φ (F.Q u v) := by
  rw [Frame.Q_apply,Frame.Q_apply,map_mul,map_star]
  rfl

variable [Fintype J]

theorem pull_projection (inj : Function.Injective φ) (p : B) (h1 : φ 1 = p)
    (onto : ∀ x, p * x * p = x → ∃ y, φ y = x)
    (Q : Matrix J J B) (q : IsStarProjection Q) (support : ∀ i j, p * Q i j * p = Q i j)
    (scalar : (∑ i, Q i i) = η • p) :
    ∃ P : Matrix J J A, IsStarProjection P ∧ (∑ i, P i i) = η • (1 : A) ∧
      ∀ i j, φ (P i j) = Q i j := by
  choose T ht using fun i j => onto (Q i j) (support i j)
  let P := Matrix.of T
  have he (i j) : φ (P i j) = Q i j := ht i j
  refine ⟨P,⟨?_,?_⟩,?_,he⟩
  · change P * P = P
    apply Matrix.ext
    intro i j
    apply inj
    simp only [Matrix.mul_apply,map_sum,map_mul,he]
    exact congrArg (fun X : Matrix J J B => X i j) q.isIdempotentElem.eq
  · change star P = P
    apply Matrix.ext
    intro i j
    apply inj
    simp only [Matrix.star_apply,map_star,he]
    exact congrArg (fun X : Matrix J J B => X i j) q.isSelfAdjoint.star_eq
  · apply inj
    rw [map_sum,real_smul,h1]
    simp only [he,scalar]
end

section
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (F : Frame c H η A)

lemma Frame.P_corner (r : ℝ) (i j : Option I) : F.p * F.P r i j * F.p = F.P r i j := by
  have left : ∀ i, F.p * F.column r i = F.column r i := by
    rintro (_|i)
    · have h : F.o r * F.p = F.o r := supported_sqrt (by
        rw [sub_mul,F.pp.isIdempotentElem.eq,smul_mul_assoc,F.D_p])
      change F.p * F.o r = F.o r
      simpa only [star_mul,F.o_star,F.pp.isSelfAdjoint.star_eq] using congrArg star h
    · have h := congrArg star (F.shift_p i)
      rw [star_mul,F.pp.isSelfAdjoint.star_eq] at h
      change F.p * F.W r i = F.W r i
      rw [Frame.W,mul_smul_comm,← mul_assoc,h]
  have right : star (F.column r j) * F.p = star (F.column r j) := by
    simpa only [star_mul,F.pp.isSelfAdjoint.star_eq] using congrArg star (left j)
  rw [Frame.P,blocks,← mul_assoc,left,mul_assoc,right]

end
end SynchronousBinary.Tsirelson.ScalarTrace
