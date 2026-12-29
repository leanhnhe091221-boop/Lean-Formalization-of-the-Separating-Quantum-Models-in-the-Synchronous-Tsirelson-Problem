import SynchronousBinary.Tsirelson.AppendixBSigns
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Appendix B.3. Certification of the five changes of sign of the characteristic
determinant over the full input boxes. Laplace expansion keeps the midpoint/radius
arithmetic separate from the intermediate value argument for real determinants. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace SynchronousBinary.Tsirelson.AppendixB
open Val

private def nominalRoots : Inputs where
  c i := (Val.center (centralMid i) centralRadius).real
  t i := (Val.center (rootMid i) rootRadius).real
  hc i := (Val.center (centralMid i) centralRadius).bound
  ht i := (Val.center (rootMid i) rootRadius).bound

private def alt : (n : ℕ) → (Fin n → Val) → Val
  | 0, _ => 0
  | n+1, f => f 0 - alt n (fun j => f j.succ)

/-- First-row Laplace expansion using certified interval operations. -/
def detBox : (n : ℕ) → (Fin n → Fin n → Val) → Val
  | 0, _ => 1
  | n+1, A => alt (n+1) (fun j =>
      A 0 j * detBox n (fun r s => A r.succ (j.succAbove s)))

private theorem alt_real (n : ℕ) (f : Fin n → Val) :
    (alt n f).real = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (f j).real := by
  induction n with
  | zero =>
    rw [Fintype.sum_empty]
    change (0 : ℤ) / (scale : ℝ) = 0
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (f 0).real - (alt n (fun j => f j.succ)).real = _
    rw [ih, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_mul]

theorem detBox_real (n : ℕ) (A : Fin n → Fin n → Val) :
    (detBox n A).real = Matrix.det (Matrix.of fun i j => (A i j).real) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    change ((scale : ℤ) : ℝ) / scale = 1
    rw [Int.cast_natCast, div_self hs]
  | succ n ih =>
    rw [detBox, alt_real, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : ℝ) ^ j.val * ((A 0 j).real *
      (detBox n (fun r s => A r.succ (j.succAbove s))).real) = _
    rw [ih, ← mul_assoc]
    rfl

/-- Left and right endpoints have zero radius. -/
def rootLeft (i : Fin 5) : Val := center (rootMid i - rootRadius) 0
def rootRight (i : Fin 5) : Val := center (rootMid i + rootRadius) 0

def shiftedBox (u : Inputs) (x : Val) : Val :=
  detBox 5 (fun j k => if j = k then K u j k - x else K u j k)

def shifted (u : Inputs) (x : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun j k => (K u j k).real - if j=k then x else 0)

theorem shiftedBox_real (u : Inputs) (x : Val) :
    (shiftedBox u x).real = shifted u x.real := by
  unfold shiftedBox shifted
  rw [detBox_real]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, sub_zero]

private def changes (l r : Val) : Prop :=
  (l.mid + l.rad < 0 ∧ 0 < r.mid - r.rad) ∨
  (0 < l.mid - l.rad ∧ r.mid + r.rad < 0)

private theorem endpoint_checks : ∀ i : Fin 5,
    changes (shiftedBox nominalRoots (rootLeft i)) (shiftedBox nominalRoots (rootRight i)) := by
  unfold changes
  decide +kernel

/-- Two enclosures with possibly different real coordinates but identical
arithmetic data. -/
private def Same (x y : Val) : Prop := x.mid = y.mid ∧ x.rad = y.rad

private theorem same_sub {x y z w : Val} (h : Same x y) (k : Same z w) :
    Same (x - z) (y - w) :=
  ⟨congrArg₂ (· - ·) h.1 k.1, congrArg₂ (· + ·) h.2 k.2⟩

private theorem same_mul {x y z w : Val} (h : Same x y) (k : Same z w) :
    Same (x * z) (y * w) := by
  change x.mid * z.mid / scale = y.mid * w.mid / scale ∧
    (x.rad * z.mid.natAbs + z.rad * x.mid.natAbs + x.rad * z.rad) / scale + 2 =
    (y.rad * w.mid.natAbs + w.rad * y.mid.natAbs + y.rad * w.rad) / scale + 2
  rw [h.1, h.2, k.1, k.2]
  exact ⟨rfl, rfl⟩

private theorem alt_same (n : ℕ) (f g : Fin n → Val) (h : ∀ i, Same (f i) (g i)) :
    Same (alt n f) (alt n g) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [alt, alt]
    exact same_sub (h 0) (ih _ _ (fun i => h i.succ))

private theorem detBox_same (n : ℕ) (f g : Fin n → Fin n → Val)
    (h : ∀ i j, Same (f i j) (g i j)) : Same (detBox n f) (detBox n g) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [detBox, detBox]
    apply alt_same
    intro j
    exact same_mul (h 0 j) (ih _ _ (fun r s => h r.succ (j.succAbove s)))

private theorem shifted_same (u : Inputs) (x : Val) :
    Same (shiftedBox u x) (shiftedBox nominalRoots x) := by
  unfold shiftedBox
  apply detBox_same
  intro i j
  have hk : Same (K u i j) (K nominalRoots i j) := ⟨rfl, rfl⟩
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    exact same_sub hk ⟨rfl, rfl⟩
  · rw [if_neg h, if_neg h]
    exact hk

private theorem val_neg {x : Val} (h : x.mid + x.rad < 0) : x.real < 0 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hm : (x.mid : ℝ) + x.rad < 0 := by exact_mod_cast h
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [zero_mul]
  linarith only [hm, (abs_le.mp x.bound).2]

private theorem val_pos {x : Val} (h : 0 < x.mid - x.rad) : 0 < x.real := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hm : (0 : ℝ) < x.mid - (x.rad : ℝ) := by exact_mod_cast h
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [zero_mul]
  linarith only [hm, (abs_le.mp x.bound).1]

/-- Strict sign change holds for every choice of the six central entries
within the prescribed error boxes. -/
theorem determinant_sign_change (u : Inputs) (i : Fin 5) :
    (shifted u (rootLeft i).real < 0 ∧ 0 < shifted u (rootRight i).real) ∨
    (0 < shifted u (rootLeft i).real ∧ shifted u (rootRight i).real < 0) := by
  have hl := shifted_same u (rootLeft i)
  have hr := shifted_same u (rootRight i)
  have h : changes (shiftedBox u (rootLeft i)) (shiftedBox u (rootRight i)) := by
    unfold changes
    rw [hl.1, hl.2, hr.1, hr.2]
    exact endpoint_checks i
  rw [← shiftedBox_real, ← shiftedBox_real]
  rcases h with h | h
  · exact .inl ⟨val_neg h.1, val_pos h.2⟩
  · exact .inr ⟨val_pos h.1, val_neg h.2⟩

theorem root_exists (u : Inputs) (i : Fin 5) :
    ∃ x : ℝ, |x * scale - rootMid i| ≤ (rootRadius : ℝ) ∧ shifted u x = 0 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hrad : (0 : ℝ) ≤ rootRadius := by positivity
  have le : (rootLeft i).real ≤ (rootRight i).real := by
    simp only [rootLeft, rootRight, center, Int.cast_sub, Int.cast_natCast, Int.cast_add]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hc : Continuous (shifted u) := by
    unfold shifted
    apply Continuous.matrix_det
    apply continuous_matrix
    intro j k
    by_cases h : j = k
    · simp only [Matrix.of_apply, if_pos h]
      exact continuous_const.sub continuous_id
    · simp only [Matrix.of_apply, if_neg h]
      exact continuous_const
  have hzero : (0 : ℝ) ∈ (shifted u) '' Set.Icc (rootLeft i).real (rootRight i).real := by
    rcases determinant_sign_change u i with h | h
    · exact intermediate_value_Icc le hc.continuousOn ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' le hc.continuousOn ⟨h.2.le,h.1.le⟩
  obtain ⟨x, ⟨hl,hr⟩, he⟩ := hzero
  refine ⟨x, ?_, he⟩
  simp only [rootLeft, rootRight, center, Int.cast_sub, Int.cast_natCast, Int.cast_add,
    div_le_iff₀ hs, le_div_iff₀ hs] at hl hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- The intervals are strictly ordered, so the selected roots are distinct. -/
theorem Inputs.roots_strictMono (u : Inputs) : StrictMono u.t := by
  have hbox : ∀ i j : Fin 5, i < j → rootMid i + rootRadius < rootMid j - rootRadius := by
    decide +kernel
  intro i j hij
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hgap : (rootMid i : ℝ) + rootRadius < (rootMid j : ℝ) - rootRadius := by
    exact_mod_cast hbox i j hij
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith only [hgap, (abs_le.mp (u.ht i)).2, (abs_le.mp (u.ht j)).1]

/-- Altering only the root coordinates leaves the multiplier unchanged. -/
theorem K_coeff_congr {u v : Inputs} (hc : v.c = u.c) (j k : Fin 5) :
    (K v j k).real = (K u j k).real := by
  cases u
  cases v
  simp only at hc
  subst_vars
  fin_cases j <;> fin_cases k <;> rfl

/-- Choose all five roots simultaneously without altering the central coefficients. -/
theorem roots_exist (u : Inputs) : ∃ v : Inputs, v.c = u.c ∧ ∀ i,
    Matrix.det (Matrix.of fun j k => (K v j k).real - if j=k then v.t i else 0) = 0 := by
  choose t hbox hzero using root_exists u
  let v : Inputs := ⟨u.c, t, u.hc, hbox⟩
  have hc : v.c = u.c := rfl
  refine ⟨v, hc, fun i => ?_⟩
  simp only [K_coeff_congr hc]
  exact hzero i

end SynchronousBinary.Tsirelson.AppendixB
