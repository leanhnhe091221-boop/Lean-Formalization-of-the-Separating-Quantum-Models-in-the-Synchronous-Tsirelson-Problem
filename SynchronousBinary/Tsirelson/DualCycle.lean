import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! §16.2. Inverting a weighted five-cycle modulo vertex-diagonal terms.
We work with the pullback to edge coordinates, so that the proof does not
need a choice of generalized inverse. Labels increase cyclically. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Dual

abbrev Ix := Fin 5
abbrev Coeff := Ix → Ix → ℝ

/-- Mixed difference, i.e. the entries of ∂ M ∂ᵀ. -/
def diff (M : Coeff) (i j : Ix) : ℝ :=
  M i j - M i (j+1) - M (i+1) j + M (i+1) (j+1)

def diag (v : Ix → ℝ) : Coeff := fun i j => if i = j then v i else 0

def resistance (p : Ix → ℝ) (i : Ix) : ℝ := p i * ∑ j, p j

/-- Solves both positive systems of §16.2, with strides two and one. -/
theorem cycle_products (s : Ix) (h : Ix → ℝ) (hh : ∀ i, 0 < h i) :
    ∃ p : Ix → ℝ, (∀ i, 0 < p i) ∧ ∀ i, p i * p (i+s) = h i := by
  let f (i : Ix) := Real.log (h i)
  let l (i : Ix) := (f i - f (i+s) + f (i+s+s) - f (i+s+s+s) + f (i+s+s+s+s)) / 2
  refine ⟨fun i => Real.exp (l i), fun i => Real.exp_pos _, ?_⟩
  intro i
  have cyc : ∀ i s : Ix, i+s+s+s+s+s = i := by decide
  have hl : l i + l (i+s) = f i := by unfold l; rw [cyc]; ring
  rw [← Real.exp_add, hl, Real.exp_log (hh i)]

theorem sum_shift {V : Type*} [AddCommMonoid V] (f : Ix → V) :
    ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Ix)) f

theorem diff_symmetric {M : Coeff} (hM : ∀ i j, M i j = M j i) (i j : Ix) :
    diff M i j = diff M j i := by
  unfold diff
  rw [hM i j, hM i (j+1), hM (i+1) j, hM (i+1) (j+1)]
  ring

theorem diff_zero_sum (M : Coeff) (i : Ix) : ∑ j, diff M i j = 0 := by
  simp only [diff, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shift]
  ring

theorem diag_symmetric (v : Ix → ℝ) (i j : Ix) : diag v i j = diag v j i := by
  by_cases h : i = j
  · rw [h]
  · simp [diag, h, Ne.symm h]

theorem diag_next (v : Ix → ℝ) (i : Ix) : diff (diag v) i (i+1) = -v (i+1) := by
  have hn : ∀ i : Ix, i ≠ i+1 ∧ i ≠ i+1+1 ∧ i+1 ≠ i+1+1 := by decide
  simp [diff, diag, (hn i).1, (hn i).2.1, (hn i).2.2]

theorem diag_two (v : Ix → ℝ) (i : Ix) : diff (diag v) i (i+2) = 0 := by
  have hn : ∀ i : Ix, i ≠ i+2 ∧ i ≠ i+2+1 ∧ i+1 ≠ i+2 ∧ i+1 ≠ i+2+1 := by decide
  simp [diff, diag, (hn i).1, (hn i).2.1, (hn i).2.2.1, (hn i).2.2.2]

/-- Symmetric matrices of zero row sum supported on the diagonal and
nearest neighbours are precisely pullbacks of diagonal forms. -/
theorem neighbor_diagonal (N : Coeff) (sym : ∀ i j, N i j = N j i)
    (row : ∀ i, ∑ j, N i j = 0) (two : ∀ i, N i (i+2) = 0) :
    ∃ d : Ix → ℝ, ∀ i j, N i j = diff (diag d) i j := by
  let d (i : Ix) := -N (i-1) i
  have adj (i : Ix) : N i (i+1) = diff (diag d) i (i+1) := by
    simp [diag_next, d]
  have nonadj (i : Ix) : N i (i+2) = diff (diag d) i (i+2) := by
    rw [two, diag_two]
  have off (i j : Ix) (hne : j ≠ i) : N i j = diff (diag d) i j := by
    have cases5 : ∀ i j : Ix, j = i ∨ j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
    rcases cases5 i j with h|h|h|h|h
    · exact (hne h).elim
    · rw [h, adj]
    · rw [sym, diff_symmetric (diag_symmetric d), h, adj]
    · rw [h, nonadj]
    · rw [sym, diff_symmetric (diag_symmetric d), h, nonadj]
  refine ⟨d, fun i j => ?_⟩
  by_cases h : j = i
  · subst j
    have he : ∑ j ∈ Finset.univ.erase i, N i j =
        ∑ j ∈ Finset.univ.erase i, diff (diag d) i j :=
      Finset.sum_congr rfl (fun j hj => off i j (Finset.mem_erase.mp hj).1)
    have h1 := row i
    have h2 := diff_zero_sum (diag d) i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h1 h2
    linarith
  · exact off i j h

/-- A purely algebraic certificate obtained from the five signs.
The last equality is ∂(M − diag d)∂ᵀ = diag r − ppᵀ with rᵢ = pᵢ ∑ pⱼ.
The variables a remove the edge weights when scaling the primal tuple. -/
structure CycleData (M : Coeff) where
  p : Ix → ℝ
  d : Ix → ℝ
  a : Ix → ℝ
  hp : ∀ i, 0 < p i
  ha : ∀ i, 0 < a i
  products : ∀ i, a i * a (i+1) = resistance p i
  pullback : ∀ i j, diff M i j - diff (diag d) i j =
    diag (resistance p) i j - p i * p j

theorem resistance_pos {p : Ix → ℝ} (hp : ∀ i, 0 < p i) (i : Ix) :
    0 < resistance p i :=
  mul_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty)

/-- The five distance-two signs suffice without any restriction on the
other ten independent entries of the symmetric coefficient matrix. -/
theorem cycle_data (M : Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, diff M i (i+2) < 0) : Nonempty (CycleData M) := by
  obtain ⟨p, hp, prod⟩ := cycle_products 2 (fun i => -diff M i (i+2))
    (fun i => neg_pos.mpr (signs i))
  obtain ⟨a, ha, pa⟩ := cycle_products 1 (resistance p) (resistance_pos hp)
  let N (i j : Ix) := diff M i j - diag (resistance p) i j + p i * p j
  have hN (i j : Ix) : N i j = N j i := by
    unfold N
    rw [diff_symmetric sym, diag_symmetric, mul_comm]
  have h0 (i : Ix) : ∑ j, N i j = 0 := by
    simp only [N, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      diff_zero_sum, ← Finset.mul_sum]
    simp [diag, resistance]
  have h2 (i : Ix) : N i (i+2) = 0 := by
    have hn : ∀ i : Ix, i ≠ i+2 := by decide
    simp [N, prod, diag, hn i]
  obtain ⟨d, hd⟩ := neighbor_diagonal N hN h0 h2
  refine ⟨⟨p, d, a, hp, ha, pa, fun i j => ?_⟩⟩
  rw [← hd]
  unfold N
  ring

end SynchronousBinary.Tsirelson.Dual
