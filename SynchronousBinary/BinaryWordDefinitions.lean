import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic

/-! The integer numerator of a periodic binary fraction. The first list entry
is the most significant digit, so the period denominator is 2^length - 1. -/
namespace SynchronousBinary.BinaryWord

def numeral (w : List Bool) : ℕ := Nat.ofDigits 2 (w.reverse.map Bool.toNat)

def orbitWord {I : Type*} (k : ℕ) (δ : I ≃ I) (e : I → Bool) (i : I) : List Bool :=
  List.ofFn (fun n : Fin k => e ((δ^(n:ℕ)) i))

def Primitive {I : Type*} (k : ℕ) (δ : I ≃ I) (e : I → Bool) : Prop :=
  Function.Injective (orbitWord k δ e)

end SynchronousBinary.BinaryWord
