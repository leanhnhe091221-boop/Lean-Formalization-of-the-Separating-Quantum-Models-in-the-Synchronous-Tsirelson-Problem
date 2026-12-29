import SynchronousBinary.Tsirelson.HornBlockMatrix

/-! Off-diagonal edge operators for the spectral flags. Their sum of
squares is the average flag sum on the rows and the flag on each column. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Block
open Matrix SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

abbrev Col (D : ℕ) := Fin 3 × Fin D
abbrev Site (D : ℕ) := Fin D ⊕ Col D
abbrev Edge (D : ℕ) := Fin D × Col D
abbrev RowMat (B G : Type) (D : ℕ) := Matrix (Site D × G) (Site D × G) B

def rate (D : ℕ) := 1 / (D:ℝ)
def scale (D : ℕ) := Real.sqrt (rate D)

lemma scale_sq (D : ℕ) : scale D * scale D = rate D := by
  exact Real.mul_self_sqrt (by unfold rate; positivity)

variable {D : ℕ} {B : Type} [CStarAlgebra B] (E : Col D → B)

def edge (i : Edge D) : Matrix (Site D) (Site D) B :=
  scale D • (single (.inl i.1) (.inr i.2) (E i.2) + single (.inr i.2) (.inl i.1) (E i.2))

def face (i : Edge D) : Matrix (Site D) (Site D) B :=
  single (.inl i.1) (.inl i.1) (E i.2) + single (.inr i.2) (.inr i.2) (E i.2)

variable (he : ∀ q, IsStarProjection (E q))

include he in
theorem edge_star (i : Edge D) : star (edge E i) = edge E i := by
  simp [edge,star_eq_conjTranspose, (he i.2).isSelfAdjoint.star_eq,add_comm]

include he in
theorem edge_sq (i : Edge D) : edge E i * edge E i = rate D • face E i := by
  unfold edge face
  rw [smul_mul_assoc, mul_smul_comm, smul_smul,scale_sq]
  simp only [add_mul,mul_add, single_mul_single_of_ne _ _ _ _ Sum.inr_ne_inl,
    single_mul_single_of_ne _ _ _ _ Sum.inl_ne_inr,single_mul_single_same,
    (he i.2).isIdempotentElem.eq,zero_add,add_zero]
  rw [add_comm]

include he in
theorem face_edge (i : Edge D) : face E i * edge E i = edge E i := by
  unfold edge face
  rw [mul_smul_comm]
  simp only [add_mul,mul_add, single_mul_single_of_ne _ _ _ _ Sum.inr_ne_inl,
    single_mul_single_of_ne _ _ _ _ Sum.inl_ne_inr,single_mul_single_same,
    (he i.2).isIdempotentElem.eq,zero_add,add_zero]

def panel (x : B) : Site D → B := Sum.elim (fun _ => x) E
def mean : B := rate D • (∑ q, E q)

theorem face_sum (hD : 0 < D) :
    (∑ i, rate D • face E i) = diagonal (panel E (mean E)) := by
  have hd : (D:ℝ) ≠ 0 := by positivity
  ext (i|i) (j|j)
  · rw [Matrix.sum_apply, Fintype.sum_prod_type]
    by_cases h : i = j
    · subst j
      simp [face,single_apply,panel,mean,Finset.sum_ite_irrel,Finset.smul_sum]
    · have no (x) : ¬ (x = i ∧ x = j) := fun ha => h (ha.1.symm.trans ha.2)
      simp [face,h,no]
  · rw [Matrix.sum_apply]
    simp [face]
  · rw [Matrix.sum_apply]
    simp [face]
  · rw [Matrix.sum_apply, Fintype.sum_prod_type]
    by_cases h : i = j
    · subst j
      simp [face,single_apply,panel, ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,rate,hd]
    · have no (x) : ¬ (x = i ∧ x = j) := fun ha => h (ha.1.symm.trans ha.2)
      simp [face,h,no]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (u : Edge D → G) (hu : ∀ i, u i * u i = 1)

def entry (i : Edge D) : RowMat B G D := label (u i) (edge E i)

omit [Fintype G] in
include hu he in
theorem entry_star (i : Edge D) : star (entry E u i) = entry E u i := by
  unfold entry
  rw [label_star,edge_star E he,inv_eq_of_mul_eq_one_right (hu i)]

include hu he in
theorem entry_sq (i : Edge D) :
    entry E u i * entry E u i = label (1:G) (rate D • face E i) := by
  rw [entry, label_mul, hu, edge_sq E he]

include hu he in
theorem entry_cube (i : Edge D) :
    entry E u i * entry E u i * entry E u i = rate D • entry E u i := by
  rw [entry_sq E he u hu,entry,label_mul,one_mul,smul_mul_assoc,face_edge E he,label_smul]

include hu he in
theorem sum_sq (hD : 0 < D) : (∑ i, entry E u i * entry E u i) =
    diagonal (fun j => panel E (mean E) j.1) := by
  simp only [entry_sq E he u hu]
  rw [← label_diag,← face_sum E hD]
  ext i j
  simp only [label,of_apply,Matrix.sum_apply,Finset.sum_ite_irrel,Finset.sum_const_zero]

end SynchronousBinary.Tsirelson.Weighted.Horn.Block
