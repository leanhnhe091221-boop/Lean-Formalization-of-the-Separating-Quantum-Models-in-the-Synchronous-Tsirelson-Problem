/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Pictures/OrbitEnumerationTransport.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Pictures.Circuits.ReferencePicturesOrbitEnumeration

/-! # Indexed orbit enumeration commutes with a permutation equivalence -/


namespace SynchronousBinary.Pictures.OrbitEnumeration

variable {A B : Type*} [Finite A] [Finite B]
  (f : Equiv.Perm A) (g : Equiv.Perm B) (e : A ≃ B)
  (he : ∀ a, g (e a) = e (f a))

include he in
omit [Finite A] [Finite B] in
theorem pow_congr (k : Nat) (a : A) : (g ^ k) (e a) = e ((f ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, he, pow_succ', Equiv.Perm.mul_apply]

include he in
omit [Finite A] [Finite B] in
theorem length_congr (a : A) : length f a = length g (e a) := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change (f ^ k) a = a ↔ (g ^ k) (e a) = e a
  rw [pow_congr f g e he]
  exact e.injective.eq_iff.symm

omit [Finite A] [Finite B] in
theorem dart_congr (a : A) (i : Fin (length f a)) :
    dart g (e a) (finCongr (length_congr f g e he a) i) = e (dart f a i) :=
  pow_congr f g e he i.val a

end SynchronousBinary.Pictures.OrbitEnumeration
