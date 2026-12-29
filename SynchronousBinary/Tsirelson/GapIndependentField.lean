import SynchronousBinary.Tsirelson.GapIndependentRational
import SynchronousBinary.Tsirelson.AppendixADifferential

/-! Appendix A.1. The nine free coordinates consist of the eight
physical parameters and a common scalar shift. All entries of the
rational path representative are regular wherever the two sets of
reflection coordinates are nonzero. -/
noncomputable section
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix
variable {m n : ℕ} {a : Fin m → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace RationalAt

omit [DecidableEq ι] in
theorem matrix_mul {F G : (Fin m → ℝ) → Matrix ι ι ℝ}
    (hf : ∀ i j, RationalAt a (fun z => F z i j))
    (hg : ∀ i j, RationalAt a (fun z => G z i j)) (i j : ι) :
    RationalAt a (fun z => (F z * G z) i j) := by
  simp only [Matrix.mul_apply]
  exact sum _ _ fun k => (hf i k).mul (hg k j)

theorem matrix_pow {F : (Fin m → ℝ) → Matrix ι ι ℝ}
    (hf : ∀ i j, RationalAt a (fun z => F z i j)) (k : ℕ) (i j : ι) :
    RationalAt a (fun z => (F z ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split
    · exact one
    · exact zero
  | succ k ih =>
    simp only [pow_succ]
    exact matrix_mul (F := fun z => F z ^ k) ih hf i j

omit [Fintype ι] in
theorem pair (idx : ι → ℕ) {r s : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → ℕ → ℝ}
    (hr : RationalAt a r) (hs : RationalAt a s)
    (hw : ∀ i, RationalAt a (fun z => w z i)) (hn : ∀ i, w a i ≠ 0)
    (parity : ℕ) (i j : ι) :
    RationalAt a (fun z => realPair idx (r z) (s z) (w z) parity i j) := by
  have hd (l) := ((hr.mul hr).sub (hs.mul hs)).mul ((hw l).inv (hn l))
  have h2 : RationalAt a (fun _ => 2) := by simpa using nat (a := a) 2
  simp only [realPair,Matrix.of_apply]
  split
  · exact hd (idx i)
  split
  · exact one
  split
  · exact ((h2.mul ((hr.mul hr).add (hs.mul hs))).sub
      ((hw (idx j)).mul (hw (idx j)))).sub ((hd _).mul (hd _))
  · exact zero

theorem field (idx : ι → ℕ) {q : (Fin m → ℝ) → P}
    (hq : ∀ l, RationalAt a (fun z => q z l)) (hn : (n : ℝ) ≠ 0)
    (hr : Regular n (q a)) (i j : ι) :
    RationalAt a (fun z => fieldK idx n (q z) i j) := by
  have hb : RationalAt a (fun z => realB n (q z)) :=
    (((one.add (hq 0)).add (hq 1)).sub (hq 2)).mul ((nat _).inv hn)
  have hx (l) : RationalAt a (fun z => realX n (q z) l) := by
    unfold realX
    split
    · exact (one.add (hq 0)).sub ((nat l).mul hb)
    · exact ((((nat l).add one).mul hb).sub one).sub (hq 0)
  have hy (l) : RationalAt a (fun z => realY n (q z) l) := hb.sub (hx l)
  have hh (i j) : RationalAt a (fun z => fieldH idx n (q z) i j) :=
    pair idx (w := fun z => realX n (q z)) one (hq 0) hx (fun l => (hr l).1) 1 i j
  have hg (i j) : RationalAt a (fun z => fieldG idx n (q z) i j) :=
    pair idx (w := fun z => realY n (q z)) (hq 1) (hq 2) hy (fun l => (hr l).2) 0 i j
  have hhg := matrix_mul (F := fun z => fieldH idx n (q z))
    (G := fun z => fieldG idx n (q z)) hh hg i j
  have hgh := matrix_mul (F := fun z => fieldG idx n (q z))
    (G := fun z => fieldH idx n (q z)) hg hh i j
  simp only [fieldK,Matrix.of_apply]
  apply add ((((hq 5).mul (hh i j)).add ((hq 6).mul (hg i j))).add
    ((hq 7).mul (hhg.add hgh)))
  split
  · apply add (((((hq 3).mul (hx (idx i))).mul (hx (idx i))).add
      ((hq 4).mul (hx (idx i)))).add (hq 8))
    split
    · exact hq 9
    · exact zero
  · exact zero

theorem moment (idx : ι → ℕ) {q : (Fin m → ℝ) → P}
    (hq : ∀ l, RationalAt a (fun z => q z l)) (hn : (n : ℝ) ≠ 0)
    (hr : Regular n (q a)) (k : ℕ) :
    RationalAt a (fun z => fieldMoment idx n (q z) k) := by
  simp only [fieldMoment,Matrix.trace,Matrix.diag_apply]
  apply sum
  intro i
  exact matrix_pow (F := fun z => fieldK idx n (q z)) (field idx hq hn hr) _ i i

end RationalAt

def pad9 (z : Fin 9 → ℝ) : P := Fin.snoc z 0

theorem pad9_axis (z : Fin 9 → ℝ) (l : Fin 9) (t : ℝ) :
    pad9 (fun i => z i + if l = i then t else 0) = axis (pad9 z) l.castSucc t := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [pad9,axis,Fin.snoc_last,Fin.castSucc_ne_last,↓reduceIte,add_zero]
  | cast i => simp [pad9,axis]

theorem independent_moments (idx : ι → ℕ) (hn : (n : ℝ) ≠ 0)
    {p : P} (hp : p 9 = 0) (hr : Regular n p) (k : Fin 9 → ℕ)
    (hdet : (Matrix.of (fun l j : Fin 9 => momentJac idx n p l.castSucc (k j))).det ≠ 0)
    {x : Fin 9 → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun j => fieldMoment idx n (pad9 x) (k j)) := by
  let q : Fin 9 → ℝ := fun i => p i.castSucc
  have he : pad9 q = p := by
    funext j
    induction j using Fin.lastCases with
    | last => rw [pad9,Fin.snoc_last]; exact hp.symm
    | cast i => rw [pad9,Fin.snoc_castSucc]
  have hq (j) : RationalAt q (fun z => pad9 z j) := by
    induction j using Fin.lastCases with
    | last => simp only [pad9,Fin.snoc_last]; exact RationalAt.zero
    | cast i => simp only [pad9,Fin.snoc_castSucc]; exact RationalAt.coord i
  let path (l : Fin 9) (t : ℝ) := fun i => q i + if l = i then t else 0
  have hpath (l) : HasDerivAt (path l) (Pi.single l 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : l = i
    · subst i
      simpa [path] using (hasDerivAt_id' (0:ℝ)).const_add (q l)
    · simpa [path,hi,Pi.single_apply,Ne.symm hi] using hasDerivAt_const (0:ℝ) (q i)
  refine RationalAt.independent_of_minor
    (F := fun z j => fieldMoment idx n (pad9 z) (k j))
    (fun i => RationalAt.moment idx hq hn (by rw [he]; exact hr) (k i))
    path (by intro l; ext i; simp [path]) hpath ?_ hx
  simp only [path,pad9_axis,he]
  exact hdet

end SynchronousBinary.Tsirelson.AppendixA
