import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.ContrastMatching

/-! On a weighted two-point block, split a diagonal velocity into a
relative rotation of the two symmetries and a common rotation cancelling
the resulting off-diagonal entry. The singleton has zero velocity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Generator
open Matrix Response
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Edge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Rigid.Pair ι)

def row (a : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if p.flip i = j then a i else 0

theorem row_mul (a : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    (row p a * X) i j = a i * X (p.flip i) j := by
  simp [Matrix.mul_apply,row,ite_mul]

omit [Fintype ι] in
theorem row_skew {a : ι → ℝ} (ha : ∀ i, a (p.flip i) = -a i) :
    (row p a)ᵀ = -row p a := by
  ext i j
  by_cases h : p.flip i = j
  · subst j
    simp [row,p.inv i,ha]
  · have h' : p.flip j ≠ i := fun e => h (by rw [← e,p.inv j])
    simp [row,h,h']

def relative (h : ι → ℝ) (i : ι) := h i / (2*p.u*p.g i)
def common (h : ι → ℝ) (i : ι) := -(p.u * relative p h i * p.f i) / p.x i

def A : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun h := row p (relative p h)
  map_add' h k := by
    ext i j
    simp only [row, of_apply, relative, Pi.add_apply, Matrix.add_apply]
    split <;> ring
  map_smul' t h := by
    ext i j
    simp only [row, of_apply,relative,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    split <;> ring

def B : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun h := row p (common p h)
  map_add' h k := by
    ext i j
    simp only [row, of_apply, common, relative, Pi.add_apply, Matrix.add_apply]
    split <;> ring
  map_smul' t h := by
    ext i j
    simp only [row, of_apply,common,relative,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    split <;> ring

variable {h : ι → ℝ}

omit [Fintype ι] in
theorem relative_flip (he : ∀ i, h (p.flip i) = -h i) (i : ι) :
    relative p h (p.flip i) = -relative p h i := by
  simp only [relative,he,p.g_flip,neg_div]

omit [Fintype ι] in
theorem common_flip (he : ∀ i, h (p.flip i) = -h i) (i : ι) :
    common p h (p.flip i) = -common p h i := by
  by_cases hi : i = p.endpt
  · subst i
    simp [common,relative]
  rw [common,common,relative_flip p he, p.f_flip hi,p.reflect _ hi]
  ring

omit [Fintype ι] in
theorem skew_A (he : ∀ i, h (p.flip i) = -h i) :
    (A p h)ᵀ = -A p h := row_skew p (relative_flip p he)

omit [Fintype ι] in
theorem skew_B (he : ∀ i, h (p.flip i) = -h i) :
    (B p h)ᵀ = -B p h := row_skew p (common_flip p he)

omit [Fintype ι] in
theorem skew_sum (he : ∀ i, h (p.flip i) = -h i) :
    (A p h + B p h)ᵀ = -(A p h + B p h) := by
  rw [transpose_add,skew_A p he,skew_B p he,neg_add]

theorem row_lift (he : ∀ i, h (p.flip i) = -h i) :
    p.u • bracket (A p h) p.S + bracket (B p h) p.D = diagonal h := by
  change p.u • bracket (row p (relative p h)) p.S +
    bracket (row p (common p h)) (diagonal p.x) = _
  ext i j
  simp only [bracket,Matrix.add_apply, Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    row_mul p (relative p h),p.S_mul,mul_diagonal,diagonal_mul]
  rw [p.S_apply]
  simp only [row, Matrix.of_apply, p.inv i, p.g_flip, relative_flip p he, diagonal_apply]
  by_cases hi : i = p.endpt
  · subst i
    have h0 := he p.endpt
    rw [p.flip_endpt] at h0
    have hz : h p.endpt = 0 := by linarith
    simp [relative,common,hz]
  have hg := (p.g_pos hi).ne'
  have hx := p.interior_ne_zero hi
  have hu := p.hu.ne'
  rw [p.f_flip hi]
  by_cases hj : p.flip i = j
  · subst j
    have hne : i ≠ p.flip i := fun e => hi ((p.fixed _).mp e.symm)
    simp only [if_true,if_neg hne,p.reflect _ hi,common]
    field_simp
    ring
  · simp only [if_neg hj]
    by_cases hij : i = j
    · subst j
      simp only [if_true,relative]
      field_simp
      ring
    · simp only [if_neg hij]
      ring

theorem lift (he : ∀ i, h (p.flip i) = -h i) :
    p.u • bracket (A p h + B p h) p.S + p.v • bracket (B p h) p.T = diagonal h := by
  rw [← row_lift p he,← p.sum_eq]
  simp only [bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

end Edge
end SynchronousBinary.Tsirelson.Word.Generator
