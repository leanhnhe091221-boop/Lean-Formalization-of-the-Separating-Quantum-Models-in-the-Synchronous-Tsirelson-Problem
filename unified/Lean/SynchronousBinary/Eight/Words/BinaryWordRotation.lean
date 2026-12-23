import SynchronousBinary.Eight.Compression.BinaryFractionBounds
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Fin.Basic

/-! List rotations are exactly the cyclic readings used by the clock theorem.
A unique maximal cyclic reading implies primitivity. -/
namespace SynchronousBinary.BinaryWord
open Fin.NatCast

lemma finRotate_pow_apply {k : ℕ} [NeZero k] (n : ℕ) (i : Fin k) :
    (finRotate k^n) i=i+(n:Fin k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,ih]
    simp [Nat.cast_add,add_assoc]

theorem orbitWord_eq_rotate (w : List Bool) (i : Fin w.length) :
    orbitWord w.length (finRotate w.length) w.get i=w.rotate i.val := by
  let : NeZero w.length := i.neZero
  apply List.ext_getElem (by simp [orbitWord])
  intro n hn hn'
  simp only [orbitWord,List.getElem_ofFn,finRotate_pow_apply,List.get_eq_getElem,
    List.getElem_rotate,Fin.val_add,Fin.val_natCast]
  congr 1
  rw [Nat.add_mod_mod,Nat.add_comm]

theorem rotate_injective_of_no_period (w : List Bool)
    (h : ∀ n, 0<n → n<w.length → w.rotate n≠w) :
    Function.Injective (fun i : Fin w.length => w.rotate i.val) := by
  intro i j hij
  have hle (a b : Fin w.length) (hab : a.val≤b.val)
      (he : w.rotate a.val=w.rotate b.val) : a=b := by
    apply Fin.ext
    by_contra hne
    have hp : w.rotate (b.val-a.val)=w := by
      apply List.rotate_injective a.val
      change (w.rotate (b.val-a.val)).rotate a.val=w.rotate a.val
      rw [List.rotate_rotate,Nat.sub_add_cancel hab,he]
    exact h (b.val-a.val) (by omega) (by omega) hp
  rcases le_total i.val j.val with hle'|hle'
  · exact hle i j hle' hij
  · exact (hle j i hle' hij.symm).symm

theorem primitive_of_unique_maximum (w : List Bool)
    (h : ∀ n, 0<n → n<w.length → periodicFraction (w.rotate n)<periodicFraction w) :
    Primitive w.length (finRotate w.length) w.get := by
  intro i j he
  apply rotate_injective_of_no_period w (fun n hn hlen hperiod => by
    have hh := h n hn hlen
    rw [hperiod] at hh
    exact lt_irrefl _ hh)
  simpa only [orbitWord_eq_rotate] using he

end SynchronousBinary.BinaryWord
