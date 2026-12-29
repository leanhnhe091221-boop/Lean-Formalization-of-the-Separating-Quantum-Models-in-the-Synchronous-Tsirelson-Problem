import SynchronousBinary.Tsirelson.AppendixAScale
import SynchronousBinary.Tsirelson.WordVisible
import Mathlib.Analysis.Matrix.Spectrum

/-! The physical case-I field of (9.1) and the rational path formula.
All power sums in the Jacobian argument are power sums of the eigenvalues
of the original self-adjoint field. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix
variable {n : ℕ} {q : Rigid.Weights n} {p : P}

/-- Case I in §7, away from the exceptional endpoint with equal weights. -/
structure Matches (q : Rigid.Weights n) (p : P) : Prop where
  u : q.u = 1
  v : q.v = p 0
  w : q.w = p 1
  z : q.z = p 2
  sign : q.sign = -1
  different : q.w ≠ q.z
  translation : p 8 = 0
  singleton : p 9 = 0

abbrev dim (n : ℕ) : ℝ := ((2*n+1 : ℕ) : ℝ)
abbrev Square (n : ℕ) := Matrix (Rigid.Site n) (Rigid.Site n) ℝ

def physicalK (q : Rigid.Weights n) (p : P) : Square n :=
  p 3 • q.first.D ^ 2 + p 4 • q.first.D +
    p 5 • difference q.first + p 6 • difference q.second +
    p 7 • (difference q.first * difference q.second + difference q.second * difference q.first)

theorem Matches.balance (h : Matches q p) : realB (dim n) p = q.b := by
  have hb := q.balance
  rw [h.u,h.v,h.w,h.z,h.sign,neg_one_mul,← sub_eq_add_neg] at hb
  rw [realB,← hb,dim,mul_comm _ q.b,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem Matches.x (h : Matches q p) (i : Rigid.Site n) :
    realX (dim n) p i.val = q.first.x i := by
  change realX (dim n) p i.val = Rigid.coord (q.u+q.v) q.b i
  rw [realX,h.balance,Rigid.coord,h.u,h.v]
  split <;> ring

theorem Matches.y (h : Matches q p) (i : Rigid.Site n) :
    realY (dim n) p i.val = q.second.x i := by
  rw [realY,h.balance,h.x]
  rfl

theorem x_ne (q : Rigid.Weights n) (i : Rigid.Site n) : q.first.x i ≠ 0 := by
  by_cases he : i = q.first.endpt
  · rw [he,q.first.outer]
    change q.u + 1*q.v ≠ 0
    exact (add_pos q.hu (mul_pos one_pos q.hv)).ne'
  · exact q.first.interior_ne_zero he

theorem Matches.y_ne (h : Matches q p) (i : Rigid.Site n) : q.second.x i ≠ 0 := by
  by_cases he : i = q.second.endpt
  · rw [he,q.second.outer]
    change q.w + q.sign*q.z ≠ 0
    rw [h.sign,neg_one_mul,← sub_eq_add_neg]
    exact sub_ne_zero.mpr h.different
  · exact q.second.interior_ne_zero he

theorem Matches.changeH (h : Matches q p) :
    diagonal (pathScale q) * difference q.first =
      fieldH Fin.val (dim n) p * diagonal (pathScale q) := by
  have ha (i : Rigid.Site n) (hi : i.val < 2*n) (he : i.val%2 = 1) :
      pathAmp q i.val = amp q.first i := by
    rw [pathAmp,dif_pos hi]
    exact if_neg (by omega)
  have he := pair_change q q.first (first_matching q) (x_ne q) ha _ h.x
  have hu : q.first.u = 1 := h.u
  have hv : q.first.v = p 0 := h.v
  rw [hu,hv] at he
  exact he

theorem Matches.changeG (h : Matches q p) :
    diagonal (pathScale q) * difference q.second =
      fieldG Fin.val (dim n) p * diagonal (pathScale q) := by
  have ha (i : Rigid.Site n) (hi : i.val < 2*n) (he : i.val%2 = 0) :
      pathAmp q i.val = amp q.second i := by
    rw [pathAmp,dif_pos hi]
    exact if_pos he
  have he := pair_change q q.second (second_matching q) h.y_ne ha _ h.y
  have hu : q.second.u = p 1 := h.w
  have hv : q.second.v = p 2 := h.z
  rw [hu,hv] at he
  exact he

theorem Matches.K_eq (h : Matches q p) :
    fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) p =
      p 3 • q.first.D ^ 2 + p 4 • q.first.D +
      p 5 • fieldH Fin.val (dim n) p + p 6 • fieldG Fin.val (dim n) p +
      p 7 • (fieldH Fin.val (dim n) p * fieldG Fin.val (dim n) p +
        fieldG Fin.val (dim n) p * fieldH Fin.val (dim n) p) := by
  ext i j
  simp only [fieldK,of_apply,h.translation,h.singleton,ite_self,add_zero,h.x,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Rigid.Pair.D,diagonal_pow,diagonal_apply,Pi.pow_apply]
  by_cases he : i = j <;> simp only [he, ↓reduceIte] <;> ring

theorem Matches.changeK (h : Matches q p) :
    diagonal (pathScale q) * physicalK q p =
      fieldK Fin.val (dim n) p * diagonal (pathScale q) := by
  have hD : diagonal (pathScale q) * q.first.D = q.first.D * diagonal (pathScale q) := by
    rw [Rigid.Pair.D,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  rw [h.K_eq,physicalK,sq]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,h.changeH,h.changeG,hD]
  simp only [mul_assoc,h.changeH,h.changeG,hD]

theorem Matches.moments (h : Matches q p) (k : ℕ) :
    fieldMoment (Fin.val : Rigid.Site n → ℕ) (dim n) p k =
      trace (physicalK q p ^ (k+1)) := by
  have he : SemiconjBy (diagonal (pathScale q)) (physicalK q p)
      (fieldK Fin.val (dim n) p) := h.changeK
  have hp := (he.pow_right (k+1)).eq
  have hd (i : Rigid.Site n) := congrArg (fun M : Square n => M i i) hp
  simp only [diagonal_mul,mul_diagonal] at hd
  simp only [fieldMoment,trace,diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_left_cancel₀ (pathScale_pos q i).ne' ((hd i).trans (mul_comm _ _))).symm

theorem difference_selfadjoint (u : Rigid.Pair (Rigid.Site n)) :
    IsSelfAdjoint (difference u) := by
  simp only [IsSelfAdjoint,difference,star_sub,star_smul,star_trivial,u.S_selfAdjoint.star_eq,
    u.T_selfAdjoint.star_eq]

theorem physicalK_hermitian (q : Rigid.Weights n) (p : P) : (physicalK q p).IsHermitian := by
  have hD : IsSelfAdjoint q.first.D := by
    rw [← q.first.sum_eq]
    simp only [IsSelfAdjoint,star_add,star_smul,star_trivial,q.first.S_selfAdjoint.star_eq,
      q.first.T_selfAdjoint.star_eq]
  change star (physicalK q p) = _
  simp only [physicalK,star_add,star_smul,star_trivial,star_pow,star_mul,hD.star_eq,
    (difference_selfadjoint _).star_eq]
  rw [add_comm (difference q.second * difference q.first)]

theorem Matches.power_sums (h : Matches q p) (k : ℕ) :
    ∑ i, (physicalK_hermitian q p).eigenvalues i ^ (k+1) =
      fieldMoment (Fin.val : Rigid.Site n → ℕ) (dim n) p k := by
  rw [h.moments]
  symm
  conv_lhs =>
    rw [(physicalK_hermitian q p).spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
      trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,diagonal_pow,trace_diagonal]
  simp

theorem Matches.charpoly (h : Matches q p) :
    (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) p).charpoly =
      (physicalK q p).charpoly := by
  have hi : IsUnit (diagonal (pathScale q)) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (pathScale_pos q i).ne'
  obtain ⟨U,hU⟩ := hi
  have e := h.changeK
  rw [← hU] at e
  have he := congrArg (· * (↑U⁻¹ : Square n)) e
  rw [Matrix.mul_assoc _ (U : Square n),Units.mul_inv,mul_one] at he
  rw [← he,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Units.inv_mul,one_mul]

theorem Matches.visible_field (h : Matches q p) (Q : Fin 5 → Square n)
    (h₁ : Word.sym (Q 0) = q.first.S) (h₂ : Word.sym (Q 1) = q.first.T)
    (h₃ : Word.sym (Q 2) = q.second.S) (h₄ : Word.sym (Q 3) = q.second.T) :
    Word.field Q ![1,p 0,p 1,p 2] (p 3) (p 4) (p 5) (p 6) (p 7) = physicalK q p := by
  have hA : Word.plus Q ![1,p 0,p 1,p 2] 0 1 = q.first.D := by
    change (1:ℝ) • Word.sym (Q 0) + p 0 • Word.sym (Q 1) = _
    rw [h₁,h₂,←h.u,←h.v]
    exact q.first.sum_eq
  have hH : Word.minus Q ![1,p 0,p 1,p 2] 0 1 = difference q.first := by
    change (1:ℝ) • Word.sym (Q 0) - p 0 • Word.sym (Q 1) = _
    rw [h₁,h₂,←h.u,←h.v]
    rfl
  have hG : Word.minus Q ![1,p 0,p 1,p 2] 2 3 = difference q.second := by
    change p 1 • Word.sym (Q 2) - p 2 • Word.sym (Q 3) = _
    rw [h₃,h₄,←h.w,←h.z]
    rfl
  rw [Word.field,hA,hH,hG,physicalK]

end SynchronousBinary.Tsirelson.AppendixA
