import SynchronousBinary.Tsirelson.WeightedGraph

/-! Finite spectral decompositions give the nested cuts used for even cycles.
The number of atoms, locations and multiplicities can vary with the vertex. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

structure Atoms (A : Type*) [Ring A] [StarRing A] where
  n : ℕ
  loc : Fin (n+1) → ℝ
  mono : Monotone loc
  R : Fin (n+1) → A
  proj : ∀ i, IsStarProjection (R i)
  orth : ∀ i j, i ≠ j → R i * R j = 0
  total : ∑ i, R i = 1

namespace Atoms
variable (s : Atoms A)

def eval : A := ∑ i, (s.loc i : ℂ) • s.R i
def tail (i : Fin s.n) := ∑ j, if i.val < j.val then s.R j else 0

omit [Algebra ℂ A] in
theorem tail_mul (i : Fin s.n) (j : Fin (s.n+1)) :
    s.tail i * s.R j = if i.val < j.val then s.R j else 0 := by
  unfold tail
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · simp [ite_mul, (s.proj j).isIdempotentElem.eq]
  · intro k _ hkj
    simp [ite_mul, s.orth _ _ hkj]
  · simp

omit [Algebra ℂ A] in
theorem tail_nested (i j : Fin s.n) (h : i ≤ j) :
    s.tail i * s.tail j = s.tail j := by
  conv_lhs => rhs; unfold tail
  conv_rhs => unfold tail
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases h' : j.val < k.val
  · simp only [if_pos h', tail_mul, if_pos (lt_of_le_of_lt (Fin.le_def.mp h) h')]
  · simp [h']

omit [Algebra ℂ A] in
theorem tail_proj (i : Fin s.n) : IsStarProjection (s.tail i) := by
  refine ⟨s.tail_nested i i le_rfl, ?_⟩
  change star (s.tail i) = _
  simp [tail, star_sum, apply_ite, fun j => (s.proj j).isSelfAdjoint.star_eq]

def toStair : Stair A where
  n := s.n
  base := s.loc 0
  jump i := s.loc i.succ - s.loc i.castSucc
  nonneg i := sub_nonneg.mpr (s.mono (Fin.castSucc_le_succ i))
  P := s.tail
  proj := s.tail_proj
  nested := s.tail_nested

omit [Algebra ℂ A] in
theorem jump_sum (j : Fin (s.n+1)) :
    s.loc 0 + (∑ i : Fin s.n, if i.val < j.val then s.loc i.succ - s.loc i.castSucc else 0) =
      s.loc j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h (i : Fin s.n) :
        (if i.val < j.succ.val then s.loc i.succ - s.loc i.castSucc else 0) =
        (if i.val < j.castSucc.val then s.loc i.succ - s.loc i.castSucc else 0) +
          (if i = j then s.loc j.succ - s.loc j.castSucc else 0) := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [Fin.val_succ, Fin.val_castSucc, if_neg hij, add_zero]
        simp only [show i.val < j.val + 1 ↔ i.val < j.val by omega]
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    linarith

theorem staircase : s.toStair.X = s.eval := by
  have hmul (j : Fin (s.n+1)) : s.toStair.X * s.R j = (s.loc j : ℂ) • s.R j := by
    change ((s.loc 0:ℂ) • (1:A) +
      ∑ i : Fin s.n, ((s.loc i.succ - s.loc i.castSucc:ℝ):ℂ) • s.tail i) * s.R j = _
    rw [add_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
    conv_rhs => rw [← s.jump_sum j, Complex.ofReal_add, Complex.ofReal_sum,
      add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_mul_assoc, s.tail_mul]
    split_ifs <;> simp
  calc
    s.toStair.X = s.toStair.X * ∑ i, s.R i := by rw [s.total, mul_one]
    _ = s.eval := by simp only [Finset.mul_sum, hmul, eval]

end Atoms

/-- Version for an arbitrary ordered list of distinct or repeated eigenvalues
with an orthogonal resolution of the identity at each vertex. -/
theorem even_cycle_atoms {n : ℕ} [NeZero n] (hn : Even n) (τ : State A)
    (s : Fin n → Atoms A) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ Y : Fin n → M, (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (tr ((Y i)^k)).re = (τ.val ((s i).eval^k)).re) ∧
      ∑ i, w i * (tr (Y i * Y (i+1))).re ≤
        ∑ i, w i * (τ.val ((s i).eval * (s (i+1)).eval)).re := by
  simpa only [Atoms.staircase] using even_cycle hn τ (fun i => (s i).toStair) w hw

end SynchronousBinary.Tsirelson.Weighted
