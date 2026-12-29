import SynchronousBinary.Tsirelson.ContrastCoefficients
import SynchronousBinary.Tsirelson.Rigid

/-! Physical matrices of the case-II block, including both unpaired sites.
All equalities here use the ordinary real matrix trace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix
open Rigid (Site caseII leftFlip rightFlip)
set_option maxHeartbeats 1000000

variable {n : ℕ}
def bPhys (n : ℕ) : ℝ := 4 / Rigid.size n
def xPhys (i : Site n) := Rigid.coord 2 (bPhys n) i
def DPhys (n : ℕ) : Mat (2*n+1) := diagonal xPhys
def BPhys (n : ℕ) : Mat (2*n+1) := bPhys n • 1 - DPhys n

def TPhys (n : ℕ) : Mat (2*n+1) := Matrix.of fun i j =>
  if leftFlip i = j then Real.sqrt (4 - xPhys i ^ 2) else 0

def RPhys (n : ℕ) : Mat (2*n+1) := Matrix.of fun i j =>
  if rightFlip i = j then Real.sqrt (4 - (bPhys n - xPhys i) ^ 2) else 0

def sPhys (n : ℕ) : Fin 4 → Mat (2*n+1) :=
  ![(caseII n).first.S,(caseII n).first.T,(caseII n).second.S,(caseII n).second.T]

theorem bPhys_pos (n : ℕ) : 0 < bPhys n := (caseII n).hb
theorem xPhys_eq (n : ℕ) : xPhys = (caseII n).x := by
  change Rigid.coord 2 (bPhys n) = Rigid.coord (1+1) (bPhys n) (n:=n)
  norm_num

theorem xPhys_injective (n : ℕ) : Function.Injective (@xPhys n) := by
  rw [xPhys_eq]
  exact (caseII n).x_injective

theorem BPhys_eq (n : ℕ) : BPhys n = diagonal (fun i => bPhys n - xPhys i) := by
  ext i j
  by_cases h : i = j <;> simp [BPhys,DPhys,h]

theorem TPhys_apply (i j : Site n) : TPhys n i j =
    if leftFlip i = j then Real.sqrt (4 - xPhys i ^ 2) else 0 := rfl
theorem RPhys_apply (i j : Site n) : RPhys n i j =
    if rightFlip i = j then Real.sqrt (4 - (bPhys n - xPhys i) ^ 2) else 0 := rfl

theorem xPhys_first (n : ℕ) : xPhys (0 : Site n) = 2 := by
  simp [xPhys,Rigid.coord]

theorem xPhys_last (n : ℕ) : bPhys n - xPhys (Fin.last (2*n)) = 2 := by
  rw [xPhys_eq]
  have h := (caseII n).second.outer
  change bPhys n - (caseII n).x (Fin.last (2*n)) = 1 + 1 * 1 at h
  linarith

@[simp] theorem TPhys_diag (i : Site n) : TPhys n i i = 0 := by
  simp only [TPhys_apply,Rigid.leftFlip_fixed]
  split
  · subst i
    norm_num [xPhys_first]
  · rfl

@[simp] theorem RPhys_diag (i : Site n) : RPhys n i i = 0 := by
  simp only [RPhys_apply,Rigid.rightFlip_fixed]
  split
  · subst i
    norm_num [xPhys_last]
  · rfl

private theorem pair_difference (a : Rigid.Pair (Site n)) (hu : a.u = 1)
    (hv : a.v = 1) (hs : a.sign = 1) (i j : Site n) :
    (a.S - a.T) i j = if a.flip i = j then Real.sqrt (4-a.x i^2) else 0 := by
  have hf : a.f i = a.x i / 2 := by
    by_cases h : i = a.endpt
    · rw [h,a.f_endpt,a.outer,hu,hv,hs]
      norm_num
    · have hn := a.interior_ne_zero h
      rw [Rigid.Pair.f,if_neg h,hu,hv]
      field_simp
      ring
  have hg : a.g i + a.g i = Real.sqrt (4-a.x i^2) := by
    have h := a.circle i
    rw [hf] at h
    have hn : 0 ≤ a.g i := Real.sqrt_nonneg _
    rw [show 4-a.x i^2 = (a.g i+a.g i)^2 by nlinarith]
    exact (Real.sqrt_sq (by positivity)).symm
  simp only [Rigid.Pair.T,hu,hv,inv_one,one_smul,Matrix.sub_apply,Rigid.Pair.D,
    diagonal_apply,a.S_apply,hf]
  split_ifs <;> linarith

theorem sPhys_sum_left (n : ℕ) : sPhys n 0 + sPhys n 1 = DPhys n := by
  rw [DPhys,xPhys_eq]
  have h := (caseII n).first.sum_eq
  change (1:ℝ) • sPhys n 0 + (1:ℝ) • sPhys n 1 = diagonal (caseII n).x at h
  simpa only [one_smul] using h

theorem sPhys_sum_right (n : ℕ) : sPhys n 2 + sPhys n 3 = BPhys n := by
  rw [BPhys_eq,xPhys_eq]
  have h := (caseII n).second.sum_eq
  change (1:ℝ) • sPhys n 2 + (1:ℝ) • sPhys n 3 =
    diagonal (fun i => bPhys n - (caseII n).x i) at h
  simpa only [one_smul] using h

theorem sPhys_dif_left (n : ℕ) : sPhys n 0 - sPhys n 1 = TPhys n := by
  ext i j
  rw [TPhys_apply,xPhys_eq]
  exact pair_difference (caseII n).first rfl rfl rfl i j

theorem sPhys_dif_right (n : ℕ) : sPhys n 2 - sPhys n 3 = RPhys n := by
  ext i j
  rw [RPhys_apply,xPhys_eq]
  exact pair_difference (caseII n).second rfl rfl rfl i j

theorem sPhys_sq (n : ℕ) (i : Fin 4) : sPhys n i * sPhys n i = 1 := by
  fin_cases i
  · exact (caseII n).first.S_sq
  · exact (caseII n).first.T_sq
  · exact (caseII n).second.S_sq
  · exact (caseII n).second.T_sq

theorem sPhys_symm (n : ℕ) (i : Fin 4) : (sPhys n i)ᵀ = sPhys n i := by
  have h : IsSelfAdjoint (sPhys n i) := by
    fin_cases i
    · exact (caseII n).first.S_selfAdjoint
    · exact (caseII n).first.T_selfAdjoint
    · exact (caseII n).second.S_selfAdjoint
    · exact (caseII n).second.T_selfAdjoint
  simpa [IsSelfAdjoint,Matrix.star_eq_conjTranspose] using h

theorem sPhys_sum (n : ℕ) : ∑ i, sPhys n i = bPhys n • 1 := by
  rw [Fin.sum_univ_four,sPhys_sum_left,add_assoc,
    sPhys_sum_right,BPhys,add_sub_cancel]

theorem TPhys_symm (n : ℕ) : (TPhys n)ᵀ = TPhys n := by
  rw [← sPhys_dif_left,transpose_sub,sPhys_symm,sPhys_symm]

theorem RPhys_symm (n : ℕ) : (RPhys n)ᵀ = RPhys n := by
  rw [← sPhys_dif_right,transpose_sub,sPhys_symm,sPhys_symm]

theorem TPhys_pos {i : Site n} (hi : i ≠ 0) : 0 < TPhys n i (leftFlip i) := by
  rw [TPhys_apply,if_pos rfl,xPhys_eq,Real.sqrt_pos]
  have h := ((caseII n).first.inside i hi).2
  change |(caseII n).x i| < 1+1 at h
  nlinarith [sq_abs ((caseII n).x i),abs_nonneg ((caseII n).x i)]

theorem RPhys_pos {i : Site n} (hi : i ≠ Fin.last (2*n)) :
    0 < RPhys n i (rightFlip i) := by
  rw [RPhys_apply,if_pos rfl,xPhys_eq,Real.sqrt_pos]
  have h := ((caseII n).second.inside i hi).2
  change |bPhys n - (caseII n).x i| < 1+1 at h
  nlinarith [sq_abs (bPhys n - (caseII n).x i),abs_nonneg (bPhys n - (caseII n).x i)]

end SynchronousBinary.Tsirelson.Band
