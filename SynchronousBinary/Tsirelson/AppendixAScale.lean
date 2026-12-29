import SynchronousBinary.Tsirelson.AppendixAField
import SynchronousBinary.Tsirelson.RigidChain

/-! On the rigid path a single change of basis makes the forward entries
of both symmetry differences one. A backward entry is then the square of
the original amplitude. This also gives the formula (9.2) at the two
unmatched endpoints whenever the corresponding denominator is nonzero. -/
noncomputable section
set_option maxHeartbeats 600000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix
variable {n : ℕ} {ι : Type} [DecidableEq ι]

def difference (q : Rigid.Pair ι) : Matrix ι ι ℝ := q.u • q.S - q.v • q.T

def amp (q : Rigid.Pair ι) (i : ι) : ℝ := 2 * q.u * q.g i

theorem difference_alt (q : Rigid.Pair ι) :
    difference q = (2*q.u) • q.S - q.D := by
  rw [difference,← q.sum_eq]
  module

theorem diff_diag (q : Rigid.Pair ι) (i : ι) (hi : q.x i ≠ 0) :
    difference q i i = (q.u*q.u-q.v*q.v) * (q.x i)⁻¹ := by
  rw [difference_alt,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,q.S_diag,
    Rigid.Pair.D,diagonal_apply_eq]
  field_simp
  linear_combination q.diag_formula i

theorem diff_off (q : Rigid.Pair ι) {i j : ι} (h : i ≠ j) :
    difference q i j = if q.flip i = j then amp q i else 0 := by
  rw [difference_alt,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,q.S_apply,
    Rigid.Pair.D,diagonal_apply_ne _ h,if_neg h,zero_add,sub_zero]
  split <;> simp [amp]

theorem amp_square (q : Rigid.Pair ι) (i : ι) :
    amp q i * amp q i = 2 * (q.u*q.u+q.v*q.v) - q.x i*q.x i -
      difference q i i*difference q i i := by
  rw [difference_alt,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,q.S_diag,
    Rigid.Pair.D,diagonal_apply_eq,amp]
  linear_combination 4*q.u^2 * q.circle i - 2 * q.diag_formula i

theorem amp_pos (q : Rigid.Pair ι) (i : ι) (h : i ≠ q.endpt) : 0 < amp q i :=
  mul_pos (mul_pos (by norm_num) q.hu) (q.g_pos h)

def pathAmp (q : Rigid.Weights n) (k : ℕ) : ℝ :=
  if hk : k < 2*n then
    let i : Rigid.Site n := ⟨k, by omega⟩
    if k % 2 = 0 then amp q.second i else amp q.first i
  else 1

def pathScale (q : Rigid.Weights n) (i : Rigid.Site n) : ℝ :=
  ∏ k ∈ Finset.range i.val, pathAmp q k

theorem pathAmp_pos (q : Rigid.Weights n) (k : ℕ) : 0 < pathAmp q k := by
  unfold pathAmp
  split
  · dsimp only
    split
    · apply amp_pos
      change (⟨k,_⟩ : Rigid.Site n) ≠ Fin.last (2*n)
      simp only [ne_eq,Fin.ext_iff,Fin.val_last]; omega
    · apply amp_pos
      change (⟨k,_⟩ : Rigid.Site n) ≠ 0
      simp only [ne_eq,Fin.ext_iff,Fin.val_zero]; omega
  · exact one_pos

theorem pathScale_pos (q : Rigid.Weights n) (i : Rigid.Site n) :
    0 < pathScale q i := Finset.prod_pos fun _ _ => pathAmp_pos q _

theorem pathScale_step (q : Rigid.Weights n) (i j : Rigid.Site n) (h : j.val = i.val+1) :
    pathScale q j = pathScale q i * pathAmp q i.val := by
  rw [pathScale,pathScale,h,Finset.prod_range_succ]

def onMatching (p : Rigid.Pair (Rigid.Site n)) (parity : ℕ) : Prop :=
  ∀ i j : Rigid.Site n, i ≠ j → (p.flip i = j ↔
    i.val % 2 = parity ∧ j.val = i.val+1 ∨ j.val % 2 = parity ∧ i.val = j.val+1)

theorem first_matching (q : Rigid.Weights n) : onMatching q.first 1 := by
  intro i j h
  change Rigid.leftFlip i = j ↔ _
  simp only [Fin.ext_iff,Rigid.leftFlip]
  simp only [ne_eq,Fin.ext_iff] at h
  split <;> omega

theorem second_matching (q : Rigid.Weights n) : onMatching q.second 0 := by
  intro i j h
  change Rigid.rightFlip i = j ↔ _
  simp only [Fin.ext_iff,Rigid.rightFlip]
  simp only [ne_eq,Fin.ext_iff] at h
  split <;> omega

theorem pair_change (q : Rigid.Weights n) (u : Rigid.Pair (Rigid.Site n))
    {parity : ℕ} (hm : onMatching u parity) (hn : ∀ i, u.x i ≠ 0)
    (ha : ∀ i : Rigid.Site n, i.val < 2*n → i.val % 2 = parity → pathAmp q i.val = amp u i)
    (x : ℕ → ℝ) (hx : ∀ i : Rigid.Site n, x i.val = u.x i) :
    diagonal (pathScale q) * difference u =
      realPair Fin.val u.u u.v x parity * diagonal (pathScale q) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  simp only [realPair,of_apply,hx]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, diff_diag u i (hn i),mul_comm]
  rw [if_neg h,diff_off u h]
  by_cases hf : i.val % 2 = parity ∧ j.val = i.val + 1
  · rw [if_pos ((hm i j h).mpr (Or.inl hf)),if_pos hf,one_mul,pathScale_step q i j hf.2,
      ha i (by omega) hf.1]
  rw [if_neg hf]
  by_cases hb : j.val % 2 = parity ∧ i.val = j.val + 1
  · have he := (hm i j h).mpr (Or.inr hb)
    have hai : amp u i = amp u j := by rw [← he,amp,amp,u.g_flip]
    rw [if_pos he,if_pos hb,hai,pathScale_step q j i hb.2,ha j (by omega) hb.1,
      ← diff_diag u j (hn j),← amp_square]
    ring
  rw [if_neg (mt (hm i j h).mp (not_or.mpr ⟨hf,hb⟩)),if_neg hb,mul_zero,zero_mul]

end SynchronousBinary.Tsirelson.AppendixA
