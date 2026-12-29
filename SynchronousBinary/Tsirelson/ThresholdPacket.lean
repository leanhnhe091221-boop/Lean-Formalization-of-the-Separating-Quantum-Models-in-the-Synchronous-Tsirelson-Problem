import SynchronousBinary.Tsirelson.ThresholdCopies
import SynchronousBinary.Tsirelson.ThresholdFiller

/-! Pasting the finite diagonal filler over independent joint spectral bins. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Matrix
open scoped ComplexOrder

namespace Copies
variable {D : Model} {s : Atoms D.A} {n : ℕ} (C : Copies D s n)
variable {I : Type} [Fintype I] [DecidableEq I]

def paste (Q : C.T → Matrix I I ℂ) : Matrix I I C.B.A :=
  Matrix.of fun i j => ∑ t, Q t i j • C.P t

omit [DecidableEq I] in
theorem paste_mul (Q U : C.T → Matrix I I ℂ) :
    C.paste Q * C.paste U = C.paste (fun t => Q t * U t) := by
  classical
  ext i j
  simp only [paste, Matrix.mul_apply, of_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single t]
  · rw [(C.proj t).isIdempotentElem.eq, smul_smul, mul_comm]
  · intro u _ h
    rw [C.orth u t h, smul_zero]
  · simp

omit [DecidableEq I] in
theorem paste_proj (Q : C.T → Matrix I I ℂ) (hQ : ∀ t, IsStarProjection (Q t)) :
    IsStarProjection (C.paste Q) := by
  constructor
  · change C.paste Q * C.paste Q = _
    rw [paste_mul]
    simp only [fun t => (hQ t).isIdempotentElem.eq]
  · change (C.paste Q)ᴴ = C.paste Q
    ext i j
    simp only [paste, conjTranspose_apply, of_apply, star_sum, star_smul,
      fun t => (C.proj t).isSelfAdjoint.star_eq]
    apply Finset.sum_congr rfl
    intro t _
    change (Q t)ᴴ i j • _ = _
    rw [show (Q t)ᴴ = Q t from (hQ t).isSelfAdjoint.star_eq]

omit [DecidableEq I] in
theorem paste_trace (Q : C.T → Matrix I I ℂ) (z : ℂ) (hz : ∀ t, (Q t).trace = z) :
    (C.paste Q).trace = z • 1 := by
  simp only [paste, trace, diag_apply, of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  change (∑ t, (Q t).trace • C.P t) = _
  simp only [hz, ← Finset.smul_sum, C.total]

omit [Fintype I] in
theorem paste_center {J : Type} [Fintype J] (Q : C.T → J → Matrix I I ℂ) :
    (∑ j, (C.paste (fun t => Q t j) - (1/2:ℂ) • 1)) =
      C.paste (fun t => ∑ j, (Q t j - (1/2:ℂ) • 1)) := by
  ext i k
  simp only [paste, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, of_apply, one_apply,
    Finset.sum_smul, sub_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  split_ifs <;> simp [← Finset.smul_sum, ← Finset.mul_sum, C.total]

def mean (a : D.A) : C.B.A := (n:ℂ)⁻¹ • ∑ i, C.e i a
def avg (t : C.T) : ℝ := (n:ℝ)⁻¹ * ∑ i, s.loc (C.atom i t)
def centered (t : C.T) (i : Fin n) : ℝ := s.loc (C.atom i t) - C.avg t

theorem avg_eval : C.mean s.eval = ∑ t, (C.avg t : ℂ) • C.P t := by
  simp only [mean, C.decomp, avg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]

theorem centered_eval (i : Fin n) :
    (∑ t, (C.centered t i : ℂ) • C.P t) = C.e i s.eval - C.mean s.eval := by
  simp only [centered, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, C.decomp, C.avg_eval]

variable [NeZero n]
theorem centered_sum (t : C.T) : ∑ i, C.centered t i = 0 := by
  simp only [centered, avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0), one_mul, sub_self]

theorem centered_bound {R : ℝ} (hb : ∀ j, |s.loc j| ≤ R) (t : C.T) (i : Fin n) :
    |C.centered t i| ≤ 2 * R := by
  have h : |C.avg t| ≤ R := by
    unfold avg
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    refine (inv_mul_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : 0 < (n:ℝ))).mpr ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb (C.atom j t)))
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb _) h)

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
def foldIdx : Idx n → Fin n := Sum.elim id id

theorem packet (L : ℕ) (hL : 0 < L) {R : ℝ} (hb : ∀ j, |s.loc j| ≤ R) (hr : 2*R ≤ L) :
    ∃ Q : Fin L × Fin 4 → Matrix (Idx n) (Idx n) C.B.A,
      (∀ j, IsStarProjection (Q j)) ∧ (∀ j, (Q j).trace = (n:ℂ) • 1) ∧
      (∑ j, (Q j - (1/2:ℂ) • 1)) =
        diagonal (fun i => C.e (foldIdx i) s.eval - C.mean s.eval) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  choose Q hp ht he using fun t => diagonal_filler L hL (C.centered t)
    (fun i => (C.centered_bound hb t i).trans hr) (C.centered_sum t)
  refine ⟨fun j => C.paste (fun t => Q t j), fun j => C.paste_proj _ (fun t => hp t j),
    fun j => C.paste_trace _ _ (fun t => by simpa using ht t j), ?_⟩
  rw [C.paste_center]
  simp only [he, fromBlocks_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    cases i <;> simp only [paste, of_apply, diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr, foldIdx, id_eq, C.centered_eval]
  · simp [paste, diagonal_apply_ne _ h]

end Copies
end SynchronousBinary.Tsirelson.Threshold
