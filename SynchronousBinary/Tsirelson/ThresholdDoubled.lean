import SynchronousBinary.Tsirelson.ThresholdAlign
import SynchronousBinary.Tsirelson.RestrictedScalar
import SynchronousBinary.MatrixReindexStar

/-! Scalar matrix approximations to a staircase with exact centered fillers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Restricted VonNeumannFactor
open scoped ComplexOrder

namespace Factor
open Matrix MatrixAnalysis
variable (X : Space.{0}) {d : ℕ} (hd : 0 < d)
abbrev double (X : Space.{0}) (hd : 0 < d) := X.amp (d+d) (Nat.add_pos_left hd _)
abbrev DMat (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ

def place : DMat d →⋆ₐ[ℂ] (double X hd).Alg :=
  (scalarMap X (d+d) (Nat.add_pos_left hd _)).comp (MatrixFrame.reindexStar finSumFinEquiv).toStarAlgHom

theorem place_trace (A : DMat d) :
    (double X hd).tr (place X hd A) = A.trace / (d+d:ℕ) := by
  rw [place, StarAlgHom.comp_apply, scalarMap_trace]
  change (MatrixFrame.reindexStar finSumFinEquiv A).trace / (d+d:ℕ) = _
  exact congrArg (· / ((d+d:ℕ):ℂ))
    (MatrixFrame.reindexStar_diagonal_sum finSumFinEquiv id A)

def dup (A : CMatrix d) : DMat d := fromBlocks A 0 0 A
def D (p : ℝ) := place X hd (dup (initial d p))

lemma D_mul (p q : ℝ) : D X hd p * D X hd q = D X hd (min p q) := by
  unfold D dup
  rw [← map_mul, fromBlocks_multiply]
  simp only [initial_mul, mul_zero, zero_mul, zero_add, add_zero]

lemma D_proj (p : ℝ) : IsStarProjection (D X hd p) := by
  constructor
  · exact (D_mul X hd p p).trans (by rw [min_self])
  · change star (D X hd p) = _
    have hp : (initial d p)ᴴ = initial d p := (initial_proj d p).isSelfAdjoint.star_eq
    unfold D dup
    rw [← map_star, star_eq_conjTranspose, fromBlocks_conjTranspose, hp, conjTranspose_zero]

lemma dup_trace (A : CMatrix d) :
    (double X hd).tr (place X hd (dup A)) = normalizedTrace A := by
  have e : (dup A).trace = A.trace + A.trace := by
    simp [trace, Fintype.sum_sum_type, dup]
  rw [place_trace, e, normalizedTrace, Nat.cast_add, ← two_mul, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num)

lemma D_trace (p : ℝ) (hp : p ≤ 1) :
    ((double X hd).tr (D X hd p)).re = (⌊p*d⌋₊ : ℝ) / d := by
  rw [D, dup_trace, initial_trace _ _ hp]

def doubledDiag (h : Fin d → ℝ) := dup (diagonal (fun i => (h i : ℂ)))
def avg (h : Fin d → ℝ) := (∑ i, h i) / (d:ℝ)

lemma diag_trace (h : Fin d → ℝ) :
    (double X hd).tr (place X hd (doubledDiag h)) = (avg h : ℂ) := by
  rw [doubledDiag, dup_trace, normalizedTrace, trace_diagonal, avg]
  push_cast
  rfl

lemma diagonal_center (h : Fin d → ℝ) :
    doubledDiag (fun i => h i - avg h) =
      doubledDiag h - (avg h : ℂ) • (1 : DMat d) := by
  simp only [doubledDiag, dup, fromBlocks_diagonal]
  ext i j
  by_cases he : i = j
  · subst j; cases i <;> simp
  · simp [diagonal_apply_ne _ he, one_apply_ne he]

lemma scalar_filler (h : Fin d → ℝ) (R : ℝ) (hb : ∀ i, |h i| ≤ R)
    (L : ℕ) (hL : 0 < L) (hR : 2*R ≤ L) :
    ∃ Q : FillIdx L → (double X hd).Alg, (∀ j, IsStarProjection (Q j)) ∧
      (∀ j, (double X hd).tr (Q j) = 1/2) ∧
      (∑ j, (Q j - (1/2:ℂ) • 1)) = place X hd (doubledDiag h) -
        (double X hd).tr (place X hd (doubledDiag h)) • 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : |avg h| ≤ R := by
    rw [avg, abs_div, abs_of_pos hd', div_le_iff₀ hd', mul_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hh (i) : |h i - avg h| ≤ (L:ℝ) := by
    exact (abs_sub _ _).trans ((add_le_add (hb i) ha).trans (by linarith))
  have hz : ∑ i, (h i - avg h) = 0 := by
    simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne', sub_self]
  obtain ⟨P, hp, ht, he⟩ := diagonal_filler L hL _ hh hz
  refine ⟨fun i => place X hd (P i), fun i => (hp i).map _, ?_, ?_⟩
  · intro i
    rw [place_trace, ht, Fintype.card_fin, Nat.cast_add, ← two_mul]
    have hne : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · change _ = doubledDiag (fun i => h i - avg h) at he
    rw [diagonal_center] at he
    rw [diag_trace]
    simpa only [map_sum, map_sub, map_smul, map_one] using congrArg (place X hd) he

variable {n : ℕ}
def cell (p : Fin n → ℝ) (a : ℝ) (w : Fin n → ℝ) (j : Fin d) : ℝ :=
  a + ∑ i, if j.val < ⌊p i*d⌋₊ then w i else 0

lemma cell_bound (p : Fin n → ℝ) (a : ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : Fin d) : |cell p a w j| ≤ |a| + ∑ i, w i := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  split_ifs
  · exact (abs_of_nonneg (hw i)).le
  · simpa using hw i

lemma cell_sum (p : Fin n → ℝ) (a : ℝ) (w : Fin n → ℝ) :
    stairSum a w (fun i => D X hd (p i)) = place X hd (doubledDiag (cell p a w)) := by
  have he : stairSum a w (fun i => dup (initial d (p i))) =
      doubledDiag (d := d) (cell p a w) := by
    simp only [stairSum, initial, doubledDiag, dup, fromBlocks_diagonal]
    ext j k
    by_cases hj : j = k
    · subst k
      cases j <;> simp [Matrix.sum_apply, cell, apply_ite]
    · simp [Matrix.sum_apply, diagonal_apply_ne _ hj, one_apply_ne hj]
  simpa only [stairSum, map_add, map_sum, map_smul, map_one, D] using
    congrArg (place X hd) he

end Factor
end SynchronousBinary.Tsirelson.Threshold
