import SynchronousBinary.Tsirelson.ScalarScore
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Data.Matrix.Block

/-! ## A frame for every prescribed top projection
In the amplification on all words, use 1 on the lower words and Q on
the top. This works for arbitrary cost multiplicities. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

open Matrix
variable {A I : Type*} [Ring A] [StarRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

variable [DecidableEq I]

def rootNode (c : I → ℝ) {H : ℝ} (hH : 0 < H) : Node c H := Sum.inl ⟨[],hH⟩

def spread (c : I → ℝ) (H : ℝ) (Q : Matrix (TopWord c H) (TopWord c H) A) :
    Matrix (Node c H) (Node c H) A := fromBlocks 1 0 0 Q

lemma spread_projection (Q : Matrix (TopWord c H) (TopWord c H) A) (q : IsStarProjection Q) :
    IsStarProjection (spread c H Q) := by
  constructor
  · change spread c H Q * spread c H Q = _
    simp [spread,fromBlocks_multiply,q.isIdempotentElem.eq]
  · change (spread c H Q)ᴴ = _
    simp [spread,fromBlocks_conjTranspose,show Qᴴ = Q from q.isSelfAdjoint]

section Row
variable {J : Type*} [DecidableEq J] [Fintype J]
variable (B : Matrix J J A) (o : J)
def matrixArm (j : J) := B * Matrix.single j o 1

lemma arm_inner (p : IsStarProjection B) (i j : J) :
    star (matrixArm B o i) * matrixArm B o j = Matrix.single o o (B i j) := by
  change (B * Matrix.single i o 1)ᴴ * (B * Matrix.single j o 1) = _
  rw [conjTranspose_mul, show Bᴴ = B from p.isSelfAdjoint,conjTranspose_single,star_one,
    Matrix.mul_assoc,← Matrix.mul_assoc B, p.isIdempotentElem.eq]
  apply Matrix.ext
  intro u v
  by_cases a : u = o
  · subst u
    by_cases b : v = o
    · subst v; simp
    · rw [single_mul_apply_same,mul_single_apply_of_ne _ _ _ _ _ b]
      simp [Matrix.single,Ne.symm b]
  · rw [single_mul_apply_of_ne _ _ _ _ _ a]
    simp [Matrix.single,Ne.symm a]

lemma arm_outer (p : IsStarProjection B) :
    (∑ j, matrixArm B o j * star (matrixArm B o j)) = B := by
  have h (j : J) : matrixArm B o j * star (matrixArm B o j) = B * Matrix.single j j 1 * B := by
    change (B * Matrix.single j o 1) * (B * Matrix.single j o 1)ᴴ = _
    rw [conjTranspose_mul,show Bᴴ = B from p.isSelfAdjoint,conjTranspose_single,star_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc B, Matrix.single_mul_single_same,one_mul]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum,coordinate_projection_sum,
    Matrix.mul_one,p.isIdempotentElem.eq]
end Row

def nodeArm (hH : 0 < H) (Q : Matrix (TopWord c H) (TopWord c H) A) : List I →
    Matrix (Node c H) (Node c H) A :=
  Function.extend letters (matrixArm (spread c H Q) (rootNode c hH)) (fun _ => 0)

omit [StarRing A] in
lemma arm_node (hH : 0 < H) (Q : Matrix (TopWord c H) (TopWord c H) A) (j : Node c H) :
    nodeArm hH Q (letters j) = matrixArm (spread c H Q) (rootNode c hH) j :=
  letters_injective.extend_apply _ _ _

omit [StarRing A] in
lemma arm_past (hH : 0 < H) (Q : Matrix (TopWord c H) (TopWord c H) A)
    (w : List I) (h : H < cost c w) : nodeArm hH Q w = 0 := by
  apply Function.extend_apply'
  rintro ⟨j,rfl⟩
  exact h.not_ge (node_cost j)


variable [Algebra ℝ A]
variable (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
variable (Q : Matrix (TopWord c H) (TopWord c H) A) (q : IsStarProjection Q)
variable (sumQ : (∑ t, Q t t) = η • (1 : A))

/-- All projections Q on the top level lift to a canonical word frame. -/
def canonicalFrame (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (Q : Matrix (TopWord c H) (TopWord c H) A) (q : IsStarProjection Q)
    (sumQ : (∑ t, Q t t) = η • (1 : A)) :
    Frame c H η (Matrix (Node c H) (Node c H) A) := by
  let o := rootNode c hH
  let p := spread c H Q
  let V := nodeArm hH Q
  have pp : IsStarProjection p := spread_projection Q q
  have node (j : Node c H) : V (letters j) = matrixArm p o j := arm_node _ Q j
  have lower (u : Lower c H) : V u.val = matrixArm p o (Sum.inl u) := node (Sum.inl u)
  have upper (u : TopWord c H) : V u.val = matrixArm p o (Sum.inr u) := node (Sum.inr u)
  have past : ∀ w, H < cost c w → V w = 0 := arm_past hH Q
  refine ⟨hc,hH,hη,p,Matrix.single o o 1,?_,pp,V,?_,?_,?_,past,?_,?_,?_,?_⟩
  · constructor
    · change Matrix.single o o (1 : A) * Matrix.single o o 1 = _
      simp only [Matrix.single_mul_single_same,one_mul]
    · change (Matrix.single o o (1 : A))ᴴ = _
      simp
  · change V (letters o) = _
    rw [node,matrixArm]
    apply Matrix.ext
    intro i j
    by_cases h : j = o
    · subst j
      rw [Matrix.mul_single_apply_same,mul_one]
      cases i <;> simp [p,spread,o,rootNode,Matrix.single,Matrix.one_apply,eq_comm]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
      simp [Matrix.single, Ne.symm h]
  · intro w
    rcases lt_or_ge H (cost c w) with gt | le
    · rw [past _ gt,mul_zero]
    obtain ⟨j,rfl⟩ := node_of_cost le
    rw [node,matrixArm,← Matrix.mul_assoc, pp.isIdempotentElem.eq]
  · intro w
    rcases lt_or_ge H (cost c w) with gt | le
    · rw [past _ gt,zero_mul]
    obtain ⟨j,rfl⟩ := node_of_cost le
    rw [node,matrixArm,Matrix.mul_assoc,Matrix.single_mul_single_same,mul_one]

  · intro w hw
    rw [lower ⟨w,hw⟩, arm_inner _ _ pp]
    simp [p,spread]
  · intro w v hw ne
    rcases lt_or_ge H (cost c v) with gt|le
    · rw [past _ gt,mul_zero]
    obtain ⟨j,rfl⟩ := node_of_cost le
    rw [lower ⟨w,hw⟩,node,arm_inner _ _ pp]
    rcases j with a | b
    · have hne : (⟨w,hw⟩ : Lower c H) ≠ a := fun h => ne (congrArg Subtype.val h)
      simp [p, spread,hne]
    · simp [p,spread]
  · have h := arm_outer p o pp
    rw [Fintype.sum_sum_type] at h
    simp only [lower,upper]
    exact h
  · simp only [upper,arm_inner p o pp]
    simp only [p,spread, Matrix.fromBlocks_apply₂₂]
    apply Matrix.ext
    intro i j
    by_cases h : o = i ∧ o = j
    · obtain ⟨rfl,rfl⟩ := h
      simp [Matrix.sum_apply,Matrix.single,sumQ]
    · simp [Matrix.sum_apply,Matrix.single,h]

theorem canonical_top (u v : TopWord c H) :
    (canonicalFrame hc hH hη Q q sumQ).Q u v =
      Matrix.single (rootNode c hH) (rootNode c hH) (Q u v) := by
  rw [Frame.Q_apply]
  change star (nodeArm hH Q (letters (Sum.inr u))) * nodeArm hH Q (letters (Sum.inr v)) = _
  rw [arm_node,arm_node,arm_inner _ _ (spread_projection Q q)]
  rfl

end SynchronousBinary.Tsirelson.ScalarTrace
