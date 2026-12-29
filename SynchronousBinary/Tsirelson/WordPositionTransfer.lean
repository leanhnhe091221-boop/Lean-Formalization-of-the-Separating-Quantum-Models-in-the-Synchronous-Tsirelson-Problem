import SynchronousBinary.Tsirelson.WordPass
import SynchronousBinary.Tsirelson.ThresholdFive

/-! From the varying physical lines to the unconditional finite position
score for the five-test class, including the forbidden positions of h. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ComplexOrder Topology
open Threshold.Physical

variable {m : Fin 5 → ℕ} {w : Five} {f : Pos m → ℝ} {R : Phys}

def PriceRule (R : Phys) (w : Five) (f : Pos m → ℝ) :=
  ∀ i, i = 0 ∨ i = 4 → ∀ k : ℕ, ∀ hk : k < m i,
    f ⟨i,⟨k+1,by omega⟩⟩ - f ⟨i,⟨k,by omega⟩⟩ =
      w i + ∑ j ∈ univ.erase i, step m (C R) (t R) i j k

lemma price_rule (hf : PriceRule R w f) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (x : Pos m → ℝ) (hx : ∀ u : Pos m, u.1 = 1 → 0 < u.2.val → x u = 0) :
    ∀ u, price (C R) (t R) w 0 f u = f u ∨ x u = 0 := by
  rintro ⟨i,k⟩
  by_cases hk : k.val = 0
  · have he : k = 0 := Fin.ext hk
    subst k
    left; simp [price]
  by_cases hi : i = 0 ∨ i = 4
  · exact .inl (price_rec i (hf i hi) k)
  have he : i = 1 ∨ i = 2 ∨ i = 3 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> decide
    tauto
  rcases he with rfl|rfl|rfl
  · exact .inr (hx _ rfl (Nat.pos_of_ne_zero hk))
  · have := k.isLt; omega
  · have := k.isLt; omega


lemma comparison {η : ℝ} {N : Model} {P : Matrix (Pos m) (Pos m) N.A}
    (hR : Lines R) (hf : PriceRule R w f) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (hp : Solution N η P) (hz : bad 1 (lin N.real P) (dual N.real P) = 0) :
    regular (C R) (t R) w 0 f (lin N.real P) (mat N.real P) (dual N.real P) =
      2 * posScore m (C R) (t R) f (mat N.real P) := by
  have v := valid hp
  have hx := v.bad_zero 1 hz
  exact regular_limit (symm_C hR.1) v.symm (fun i => (hx i).1)
    (price_rule hf h₂ h₃ _ (fun i => (hx i).2))

/-- The trial algebra need not be a factor. -/
theorem position_transfer_face (hR : Lines R) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (hf : PriceRule R w f) {η : ℝ} (hη : 0 < η) (hη' : η < Fintype.card (Pos m))
    {X : Moments (Pos m)} (r : NormalTracialRealization X) (ht : Five.Ready (Five.space r))
    (hs : (∑ i, r.projections i) = (η : ℂ) • 1)
    (hz : ∀ k : Fin (m 1+1), 0 < k.val → r.projections ⟨1,k⟩ = 0) :
    ∃ Y : Moments (Pos m), MatrixApproximable Y ∧
      (∀ k : Fin (m 1+1), 0 < k.val → Y ⟨1,k⟩ ⟨1,k⟩ = 0) ∧
      posScore m (C R) (t R) f Y ≤ posScore m (C R) (t R) f X := by
  let N : Model := ⟨r.Hilbert,r.algebra,r.trace,r.normalized,r.cyclic,r.faithful,r.normal⟩
  have htest : FaceModel N := ht
  let P : Matrix (Pos m) (Pos m) N.A := Matrix.diagonal r.projections
  have hp : Solution N η P := by
    constructor
    · refine isStarProjection_iff'.mpr ⟨?_,?_⟩
      · simp [P,Matrix.diagonal_mul_diagonal,fun i => (r.isProjection i).isIdempotentElem.eq]
      · simp [P,Matrix.star_eq_conjTranspose,fun i => (r.isProjection i).isSelfAdjoint.star_eq]
    · rw [← Complex.coe_smul]
      simpa [P] using hs
  have hX : mat N.real P = X := by
    funext i j
    simp only [mat,P,Matrix.diagonal_apply_eq]
    exact (r.moments i j).symm
  have hbad : bad 1 (lin N.real P) (dual N.real P) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    have he : dual N.real P u u = lin N.real P u := by
      simp only [dual,lin,P,Matrix.diagonal_apply_eq,(r.isProjection u).isIdempotentElem.eq]
    rw [he,sub_self,add_zero]
    rcases u with ⟨i,k⟩
    by_cases hi : i = 1
    · subst i
      by_cases hk : 0 < k.val
      · simp [lin,P,hz k hk]
      · simp [Nat.eq_zero_of_le_zero (le_of_not_gt hk)]
    · simp [hi]

  obtain ⟨B,Q,hQ,hzQ,hle⟩ := transfer_regular_affine hR htest hp hbad hη hη' h₂ h₃ w f
  refine ⟨mat B.real Q,approximable B Q hQ 1 hzQ,?_,?_⟩
  · intro k hk
    have he := (valid hQ).bad_zero 1 hzQ ⟨1,k⟩
    exact he.1.trans (he.2 rfl hk)
  · have hstar := comparison hR hf h₂ h₃ hQ hzQ
    have htrial := comparison hR hf h₂ h₃ hp hbad
    rw [hX] at htrial hle
    exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
      (hstar.symm.trans_le (hle.trans_eq htrial))

theorem position_transfer_tested (hR : Lines R) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (hf : PriceRule R w f) {η : ℝ} (hη : 0 < η) (hη' : η < Fintype.card (Pos m))
    {X : Moments (Pos m)} (r : NormalTracialRealization X) (ht : AmplificationTest r.trace 5)
    (hs : (∑ i, r.projections i) = (η : ℂ) • 1)
    (hz : ∀ k : Fin (m 1+1), 0 < k.val → r.projections ⟨1,k⟩ = 0) :
    ∃ Y : Moments (Pos m), MatrixApproximable Y ∧
      (∀ k : Fin (m 1+1), 0 < k.val → Y ⟨1,k⟩ ⟨1,k⟩ = 0) ∧
      posScore m (C R) (t R) f Y ≤ posScore m (C R) (t R) f X :=
  position_transfer_face hR h₂ h₃ hf hη hη' r (.inl ht) hs hz

theorem position_transfer (hR : Lines R) : Threshold.PositionTransferFive (C R) (t R) := by
  intro m _ _ _ h₂ h₃ w f hf η hη hη' X r _ ht hs hz
  exact position_transfer_face hR h₂ h₃ (w := w) hf hη hη' r ht hs hz

end SynchronousBinary.Tsirelson.Word.Force
