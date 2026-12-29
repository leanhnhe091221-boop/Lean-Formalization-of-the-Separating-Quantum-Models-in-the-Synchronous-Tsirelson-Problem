import SynchronousBinary.Tsirelson.AppendixASeparation

/-! Consecutive cuts in the alternating path. The return entries at
8|9 and 9|10 vanish simultaneously. Any lower entry crossing both
cuts then vanishes to first order. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Polynomial

def siteIdx {n : ℕ} : Site ⊕ Fin n → ℕ
  | .inl i => i.val
  | .inr i => i.val + 10

variable {n : ℕ} {d : ℝ} {p : P}
abbrev frontH (d : ℝ) (p : P) := fieldH (Fin.val : Site → ℕ) d p
abbrev pathH (n : ℕ) (d : ℝ) (p : P) := fieldH (siteIdx (n := n)) d p
abbrev frontG (d : ℝ) (p : P) := fieldG (Fin.val : Site → ℕ) d p
abbrev pathG (n : ℕ) (d : ℝ) (p : P) := fieldG (siteIdx (n := n)) d p
abbrev frontK (d : ℝ) (p : P) := fieldK (Fin.val : Site → ℕ) d p
abbrev pathK (n : ℕ) (d : ℝ) (p : P) := fieldK (siteIdx (n := n)) d p

theorem h_front (i j : Site) :
    pathH n d p (.inl i) (.inl j) = frontH d p i j := by
  simp [pathH, frontH, fieldH, realPair, siteIdx]

theorem g_front (i j : Site) :
    pathG n d p (.inl i) (.inl j) = frontG d p i j := by
  simp [pathG, frontG, fieldG, realPair, siteIdx]
  rfl

theorem g_down (i : Fin n) (j : Site) :
    pathG n d p (.inr i) (.inl j) = 0 := by
  simp only [pathG,fieldG,realPair,Matrix.of_apply,reduceCtorEq,↓reduceIte]
  split_ifs <;> first | rfl | (simp only [siteIdx] at *; omega)

theorem g_up (i : Site) (j : Fin n) :
    pathG n d p (.inl i) (.inr j) = 0 := by
  simp only [pathG,fieldG,realPair,Matrix.of_apply,reduceCtorEq,↓reduceIte]
  split_ifs <;> first | rfl | (simp only [siteIdx] at *; omega)

theorem h_down (i : Fin n) (j : Site) (hj : j ≠ 9) :
    pathH n d p (.inr i) (.inl j) = 0 := by
  have hv : j.val ≠ 9 := fun h => hj (Fin.ext h)
  simp only [pathH,fieldH,realPair,Matrix.of_apply,reduceCtorEq,↓reduceIte]
  split_ifs <;> first | rfl | (simp only [siteIdx] at *; omega)

theorem h_row (j : Site) (hj : j ≠ 9) : frontH d p 9 j = 0 := by
  simp only [frontH,fieldH,realPair,Matrix.of_apply,if_neg (Ne.symm hj)]
  split_ifs <;> first | rfl | omega

theorem g_row (hd : d ≠ 0) (e : ℝ) (j : Site) (hj : j ≠ 9) :
    frontG d (test d e) 9 j = 0 := by
  by_cases hj8 : j = 8
  · subst j
    have h : realY d (test d e) 8 = -7/10 := by
      rw [realY,test_b hd,test_x hd]
      norm_num
    have h1 : test d e 1 = (d-16)/10 := rfl
    have h2 : test d e 2 = (9-d)/10 := rfl
    norm_num [frontG,fieldG,realPair,h,h1,h2,if_neg (Ne.symm hj)]
    ring
  · simp only [frontG,fieldG,realPair,Matrix.of_apply,if_neg (Ne.symm hj)]
    have hv : j.val ≠ 8 := fun h => hj8 (Fin.ext h)
    have h9 : (9 : Site).val = 9 := rfl
    split_ifs <;> first | rfl | omega

theorem h_return (hd : d ≠ 0) (e : ℝ) (i : Fin n) :
    pathH n d (test d e) (.inr i) (.inl 9) = 0 := by
  have hx : realX d (test d e) 9 = -1/2 := by rw [test_x hd]; norm_num
  simp only [pathH,fieldH,realPair,siteIdx,Matrix.of_apply,reduceCtorEq,↓reduceIte]
  split_ifs
  · omega
  · norm_num [hx]
    norm_num [test]

theorem k_front (i j : Site) :
    pathK n d p (.inl i) (.inl j) = frontK d p i j := by
  simp only [pathK,frontK,fieldK,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_sum_type,
    h_front,g_front,g_down,g_up,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    siteIdx,Sum.inl.injEq]
  rfl

theorem k_row (hd : d ≠ 0) (e : ℝ) (j : Site) (hj : j ≠ 9) :
    frontK d (test d e) 9 j = 0 := by
  have g := g_row hd e
  simp only [frontK,fieldK,Matrix.of_apply,if_neg (Ne.symm hj),h_row j hj,g j hj,
    mul_row h_row, mul_row g,mul_zero,add_zero]

theorem k_down (hd : d ≠ 0) (e : ℝ) (i : Fin n) (j : Site) :
    pathK n d (test d e) (.inr i) (.inl j) = 0 := by
  have h (i : Fin n) (j : Site) : pathH n d (test d e) (.inr i) (.inl j) = 0 := by
    by_cases hj : j = 9
    · subst j; exact h_return hd e i
    · exact h_down i j hj
  simp only [pathK,fieldK,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_sum_type,h,g_down,
    reduceCtorEq, ↓reduceIte, zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

theorem k_cross (i : Fin n) (j : Site) (hj : j ≠ 9) :
    pathK n d p (.inr i) (.inl j) =
      p 7 * (pathH n d p (.inr i) (.inl 9) * frontG d p 9 j) := by
  have hh (i : Fin n) := h_down (d := d) (p := p) i j hj
  simp only [pathK,fieldK,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_sum_type, hh,g_down,
    g_front,reduceCtorEq, ↓reduceIte, zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add]
  rw [Finset.sum_eq_single 9]
  · intro k _ hk
    exact mul_eq_zero_of_left (h_down i k hk) _
  · simp

theorem tangent_down (hd : d ≠ 0) (e : ℝ) (l : Site) (i : Fin n) (j : Site)
    (hj : j ≠ 9) :
    tangent siteIdx d (test d e) l (.inr i) (.inl j) = 0 := by
  have hp := first_axis (a := 0) (q := fun _ => test d e) (fun _ => RatF.const _) l
  have hr : Regular d (axis (test d e) l 0) := by rw [axis_zero]; exact test_regular hd e
  have h := (first_HG (siteIdx (n := n)) (RatF.const d) hd hp hr).1
  have g := (first_HG (Fin.val : Site → ℕ) (RatF.const d) hd hp hr).2
  have he := ((at_point (hp 7).diff).hasDerivAt.mul
    ((at_point (h (.inr i) (.inl 9)).diff).hasDerivAt.mul
      (at_point (g 9 j).diff).hasDerivAt)).deriv
  simp only [Pi.mul_apply,axis_zero,h_return hd e,g_row hd e j hj,mul_zero,zero_mul,add_zero] at he
  simp only [tangent, Matrix.of_apply, k_cross i j hj]
  exact he

end SynchronousBinary.Tsirelson.AppendixA
