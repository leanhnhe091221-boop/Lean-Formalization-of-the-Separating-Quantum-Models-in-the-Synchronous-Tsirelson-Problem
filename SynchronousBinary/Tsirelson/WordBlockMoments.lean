import SynchronousBinary.Tsirelson.WordRegular
import SynchronousBinary.Tsirelson.ScalarTransfer
import SynchronousBinary.MatrixQuotientMomentApproximation

/-! Boundary block moments and projection extraction when all square
defects vanish. -/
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
variable {J : Type}

section
variable {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (P : Matrix J J A)
def lin (i : J) := τ (P i i)
def mat (i j : J) := τ (P i i * P j j)
def dual (i j : J) := τ (P i j * P j i)
end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
variable {N : Model} {η : ℝ} {P : Matrix (Pos m) (Pos m) N.A}

omit [DecidableEq ι] in
lemma block_star (hp : IsStarProjection P) (i j : Pos m) : star (P i j) = P j i :=
  congrArg (fun Q => Q j i) hp.isSelfAdjoint.star_eq

omit [DecidableEq ι] in
lemma block_row (hp : IsStarProjection P) (i : Pos m) :
    (∑ j, P i j * P j i) = P i i := by
  rw [← Matrix.mul_apply,hp.isIdempotentElem.eq]

omit [DecidableEq ι] in
lemma dual_nonneg (hp : IsStarProjection P) (i j : Pos m) : 0 ≤ dual N.real P i j := by
  have hx : 0 ≤ N.τ (P i j * P j i) :=
    N.τ.map_nonneg (by rw [← block_star hp j i]; exact star_mul_self_nonneg _)
  exact (Complex.nonneg_iff.mp hx).1

omit [DecidableEq ι] in
theorem valid (hp : Solution N η P) :
    Valid η (lin N.real P) (mat N.real P) (dual N.real P) := by
  have hr (i : Pos m) : (∑ j, dual N.real P i j) = lin N.real P i := by
    simp only [dual,lin,← map_sum,block_row hp.1]
  refine ⟨fun i => ?_,fun i j => N.cyc _ _,fun i => ?_,dual_nonneg hp.1,hr,fun _ => rfl⟩
  · rw [← hr]
    exact sum_nonneg fun j _ => dual_nonneg hp.1 i j
  · rw [show (∑ j, mat N.real P i j) = N.real (P i i * ∑ j, P j j) by
      simp [mat,mul_sum],hp.2,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
    rfl


theorem project (hp : Solution N η P) (h : ι)
    (hz : bad h (lin N.real P) (dual N.real P) = 0) (i : Pos m) :
    IsStarProjection (P i i) := by
  have v := valid hp
  have hi := (v.bad_zero h hz i).1
  have hs : (∑ j ∈ univ.erase i, dual N.real P i j) = 0 := by
    rw [v.erase,← v.diag,hi,sub_self]
  have ho (j : Pos m) (hj : j ∈ univ.erase i) : P j i = 0 := by
    have hr := (sum_eq_zero_iff_of_nonneg fun j _ => v.rnonneg i j).mp hs j hj
    apply N.faithful
    rw [block_star hp.1]
    exact Complex.ext hr (Complex.nonneg_iff.mp
      (N.τ.map_nonneg (by rw [← block_star hp.1 j i]; exact star_mul_self_nonneg _))).2.symm
  have he := block_row hp.1 i
  rw [← sum_erase_add _ _ (mem_univ i),
    sum_eq_zero (fun j hj => by rw [ho j hj,mul_zero]),zero_add] at he
  exact ⟨he,block_star hp.1 i i⟩

theorem approximable {ω : Ultrafilter ℕ} (D : MatrixState ω)
    (Q : Matrix (Pos m) (Pos m) D.A) (hq : Solution (ofMatrix D) η Q)
    (h : ι) (hz : bad h (lin D.real Q) (dual D.real Q) = 0) :
    MatrixApproximable (mat D.real Q) := by
  let Z (i : Pos m) := D.quotient.symm (Q i i)
  have ha := matrixQuotient_projection_moments_approximable D.dims D.hd ω Z
    (fun i => (project hq h hz i).map D.quotient.symm.toStarAlgHom)
  have he : (fun i j => (matrixUltratrace D.dims D.hd ω (Z i * Z j)).re) = mat D.real Q := by
    funext i j
    rw [← D.preserves,map_mul]
    unfold Z
    rw [D.quotient.apply_symm_apply,D.quotient.apply_symm_apply]
    rfl
  rwa [he] at ha

end SynchronousBinary.Tsirelson.Word.Force
