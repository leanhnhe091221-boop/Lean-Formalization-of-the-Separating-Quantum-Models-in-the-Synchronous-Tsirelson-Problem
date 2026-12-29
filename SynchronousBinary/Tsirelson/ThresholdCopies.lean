import SynchronousBinary.Tsirelson.ThresholdTensor
import SynchronousBinary.Tsirelson.SmallAtoms

/-! Independent tensor copies of a finite spectral approximation and
their joint spectral resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted
open scoped ComplexOrder

structure Copies (D : Model) (s : Atoms D.A) (n : ℕ) where
  B : Model
  e : Fin n → D.A →⋆ₐ[ℂ] B.A
  pres : ∀ i a, B.tr (e i a) = D.tr a
  pair : ∀ i j, i ≠ j → ∀ a b, B.tr (e i a * e j b) = D.tr a * D.tr b
  T : Type
  [fintype : Fintype T]
  P : T → B.A
  proj : ∀ t, IsStarProjection (P t)
  orth : ∀ t u, t ≠ u → P t * P u = 0
  total : ∑ t, P t = 1
  atom : Fin n → T → Fin (s.n+1)
  decomp : ∀ i, e i s.eval = ∑ t, (s.loc (atom i t) : ℂ) • P t

attribute [instance] Copies.fintype

namespace Copies
variable {D : Model} {s : Atoms D.A} {n : ℕ}

def nil (D : Model) (s : Atoms D.A) : Copies D s 0 where
  B := D
  e := Fin.elim0
  pres i := Fin.elim0 i
  pair i := Fin.elim0 i
  T := Unit
  P := fun _ => 1
  proj _ := ⟨one_mul _, star_one _⟩
  orth _ _ h := (h (Subsingleton.elim _ _)).elim
  total := by simp
  atom := Fin.elim0
  decomp i := Fin.elim0 i

variable (C : Copies D s n)

def nextMap : Fin (n+1) → D.A →⋆ₐ[ℂ] (D.joint C.B).A :=
  Fin.cons (D.left C.B) (fun i => (D.right C.B).comp (C.e i))

@[simp] lemma nextMap_zero (a : D.A) : C.nextMap 0 a = D.left C.B a := by
  simp [nextMap]

@[simp] lemma nextMap_succ (i : Fin n) (a : D.A) :
    C.nextMap i.succ a = D.right C.B (C.e i a) := by simp [nextMap]

abbrev Next := Fin (s.n+1) × C.T

def jointP (v : C.Next) : (D.joint C.B).A :=
  D.left C.B (s.R v.1) * D.right C.B (C.P v.2)

lemma jointP_mul (v w : C.Next) : C.jointP v * C.jointP w =
    D.left C.B (s.R v.1 * s.R w.1) * D.right C.B (C.P v.2 * C.P w.2) := by
  simp only [jointP, map_mul]
  rw [mul_assoc, ← mul_assoc (D.right C.B _), ← (D.left_right C.B _ _).eq, mul_assoc,
    mul_assoc]

def succ : Copies D s (n+1) where
  B := D.joint C.B
  e := C.nextMap
  pres i a := by
    cases i using Fin.cases with
    | zero => rw [nextMap_zero, Model.tr_left]
    | succ i => rw [nextMap_succ, Model.tr_right, C.pres]
  pair i j hij a b := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rw [nextMap_zero, nextMap_succ, Model.tr_pair, C.pres]
    · rw [nextMap_zero, nextMap_succ, ← (D.left_right C.B _ _).eq, Model.tr_pair, C.pres,
        mul_comm]
    · rw [nextMap_succ, nextMap_succ, ← map_mul, Model.tr_right, C.pair]
      exact fun h => hij (congrArg Fin.succ h)
  T := C.Next
  P := C.jointP
  proj v := by
    constructor
    · change C.jointP v * C.jointP v = C.jointP v
      rw [C.jointP_mul, (s.proj v.1).isIdempotentElem.eq, (C.proj v.2).isIdempotentElem.eq]
      rfl
    · change star (C.jointP v) = C.jointP v
      rw [jointP, star_mul, ← map_star, ← map_star, (s.proj v.1).isSelfAdjoint.star_eq,
        (C.proj v.2).isSelfAdjoint.star_eq, ← (D.left_right C.B _ _).eq]
  orth v w h := by
    rw [C.jointP_mul]
    by_cases h' : v.1 = w.1
    · rw [C.orth _ _ (fun he => h (Prod.ext h' he)), map_zero, mul_zero]
    · rw [s.orth _ _ h', map_zero, zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [jointP, ← Finset.mul_sum, ← map_sum, C.total, s.total, map_one, mul_one]
  atom := Fin.cons Prod.fst (fun i t => C.atom i t.2)
  decomp i := by
    cases i using Fin.cases with
    | zero =>
      rw [nextMap_zero, Fintype.sum_prod_type]
      simp only [Fin.cons_zero, jointP, ← Finset.smul_sum, ← Finset.mul_sum, ← map_sum,
        C.total, map_one, mul_one]
      simp only [Atoms.eval, map_sum, map_smul]
    | succ i =>
      rw [nextMap_succ, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fin.cons_succ, jointP, ← Finset.smul_sum, ← Finset.sum_mul, ← map_sum,
        s.total, map_one, one_mul]
      simp only [C.decomp, map_sum, map_smul]

def build (D : Model) (s : Atoms D.A) : (n : ℕ) → Copies D s n
  | 0 => nil D s
  | n+1 => (build D s n).succ

end Copies

theorem bounded_atoms {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) {x : N.toStarSubalgebra} (hx : IsSelfAdjoint x)
    {R : ℝ} (hR : ‖x‖ ≤ R) (n : ℕ) :
    ∃ s : Atoms N.toStarSubalgebra, (∀ i, |s.loc i| ≤ 3 * R) ∧
      ‖s.eval - x‖ ≤ 2 * R / ((n:ℝ)+1) := by
  obtain ⟨t, _, _, _, ht, hb⟩ := stair_mesh N hx hR n
  refine ⟨t.toAtoms, ?_, t.toAtoms_eval ▸ ht⟩
  intro i
  refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans hb)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  split_ifs
  · exact (abs_of_nonneg (t.nonneg _)).le
  · simpa using t.nonneg j

end SynchronousBinary.Tsirelson.Threshold
