import SynchronousBinary.Tsirelson.HornBlockEdges

/-! Read the rectangular flag matrix in the upper-right corner of
the sum of all edge operators. Extend its right kernel by zero. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Block
open Matrix SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {D : ℕ} {B G : Type} [CStarAlgebra B]
abbrev ColMat (B G : Type) (D : ℕ) := Matrix (Col D × G) (Col D × G) B

def corner (K : ColMat B G D) : RowMat B G D :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | .inr a, .inr b => K (a,i.2) (b,j.2)
    | _, _ => 0

theorem corner_star (K : ColMat B G D) : star (corner K) = corner (star K) := by
  ext ⟨i,g⟩ ⟨j,h⟩
  cases i <;> cases j <;> simp [corner]

variable [Fintype G]

theorem corner_mul (K L : ColMat B G D) : corner K * corner L = corner (K * L) := by
  ext ⟨i,g⟩ ⟨j,h⟩
  cases i <;> cases j <;> simp [corner, mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem corner_proj {K : ColMat B G D} (hk : IsStarProjection K) :
    IsStarProjection (corner K) :=
  ⟨by rw [IsIdempotentElem,corner_mul,hk.isIdempotentElem.eq],
   by rw [IsSelfAdjoint,corner_star,hk.isSelfAdjoint.star_eq]⟩

variable [DecidableEq G] (E : Col D → B)

theorem corner_diag {K : ColMat B G D} (h : K * diagonal (fun j => E j.1) = K)
    (x : B) : corner K * diagonal (fun j => panel E x j.1) = corner K := by
  ext ⟨i,g⟩ ⟨j,k⟩
  rw [mul_diagonal]
  cases i <;> cases j <;> simp [corner,panel]
  simpa only [mul_diagonal] using congrFun (congrFun h _ ) _

theorem corner_sum [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ)
    (K : ColMat B G D) : (amp τ (rep (corner K))).re =
      (∑ j, (τ (K j j)).re) / (4 * (D:ℝ) * Fintype.card G) := by
  rw [amp_re]
  congr 1
  · simp [Fintype.sum_prod_type,Fintype.sum_sum_type,corner]
  · simp only [Site,Col,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat]
    ring

variable [Group G] (u : Edge D → G)

/-- Each rectangular scalar block is a multiple of a permutation matrix. -/
def coeff (a : Fin D × G) (b : Col D × G) : ℂ :=
  if a.2 = u (a.1,b.1) * b.2 then scale D else 0

def rect : Matrix (Fin D × G) (Col D × G) B :=
  Matrix.of fun a b => coeff u a b • E b.1

omit [Fintype G] in
theorem upper_right (r : Fin D) (q : Col D) (g h : G) :
    (∑ i, entry E u i) (.inl r,g) (.inr q,h) = rect E u (r,g) (q,h) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (r,q)]
  · simp [entry,edge,label,rect,coeff,ite_smul, Complex.coe_smul]
  · rintro ⟨s,t⟩ _ hst
    have no : ¬ (s = r ∧ t = q) := by simpa only [ne_eq,Prod.mk.injEq] using hst
    simp [entry,edge,label,single_apply,no]
  · simp

omit [Fintype G] in
theorem lower_right (r q : Col D) (g h : G) :
    (∑ i, entry E u i) (.inr r,g) (.inr q,h) = 0 := by
  simp [Matrix.sum_apply,entry,edge,label]

theorem sum_corner {K : ColMat B G D} (h : rect E u * K = 0) :
    (∑ i, entry E u i) * corner K = 0 := by
  ext ⟨i,g⟩ ⟨j,k⟩
  rw [mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type]
  cases j with
  | inl j => simp [corner]
  | inr j =>
    cases i with
    | inr i => simp [corner,lower_right]
    | inl i =>
      have ha := congrFun (congrFun h (i,g)) (j,k)
      rw [mul_apply,Fintype.sum_prod_type] at ha
      simpa only [upper_right,corner,of_apply,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,zero_add] using ha

theorem corner_kernel (he : ∀ q, IsStarProjection (E q)) (hu : ∀ i, u i * u i = 1)
    {K : ColMat B G D} (hk : IsStarProjection K) (h : rect E u * K = 0) :
    corner K * (∑ i, entry E u i) = 0 := by
  have hs : star (∑ i, entry E u i) = ∑ i, entry E u i := by
    simp only [star_sum,entry_star E he u hu]
  simpa only [star_mul,star_zero,hs,(corner_proj hk).isSelfAdjoint.star_eq] using
    congrArg star (sum_corner E u h)

end SynchronousBinary.Tsirelson.Weighted.Horn.Block
