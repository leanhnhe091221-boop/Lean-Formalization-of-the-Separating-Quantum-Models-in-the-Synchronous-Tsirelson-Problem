import SynchronousBinary.Tsirelson.ScalarTransport
import SynchronousBinary.Tsirelson.WordLengths
import SynchronousBinary.Tsirelson.WordScore

/-! ## The second face transfer on the six positive labels -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

open _root_.SynchronousBinary.Tsirelson.Word

def digit : Option (Fin 5) → Fin 7
  | none => 0
  | some i => ⟨i.val+1,by omega⟩

def Dformula (c d : Fin 7 → ℝ) (s : Fin 5 → Fin 5 → ℝ) (z : Fin 5 → ℝ)
    (L : Fin 7 → ℕ) (a b : Option (Fin 5)) : ℝ :=
  if a = b then secondDiag c d L (digit a)
  else match a,b with
    | some i,some j => s i j + L 6 * c 6
    | some i,none | none,some i => z i + L 6 * c 6
    | none,none => secondDiag c d L 0

def SecondTransfer (C : Model → Prop) (c d : Fin 7 → ℝ)
    (s : Fin 5 → Fin 5 → ℝ) (z : Fin 5 → ℝ)
    (E : Option (Fin 5) → Option (Fin 5) → ℝ) : Prop :=
  ∀ L : Fin 7 → ℕ, (∀ i, 3 ≤ L i) → Pairwise (fun i j => Nat.Coprime (L i) (L j)) →
    Function.Injective L → ∀ (m : Fin 5 → ℕ) (N : ℕ), 2 < N → (∀ i, 2 * m i < N) →
    ∀ η r : ℝ, 0 < η → η < Fintype.card (Pos m) →
    ∀ [Fintype (Lower (labelCost m N) 1)] [Fintype (TopWord (labelCost m N) 1)],
    0 < r → r * (Fintype.card (Lower (labelCost m N) 1) + η) = 1 →
    FaceTransfer C (labelCost m N) 1 η r (Dformula c d s z L) E Set.univ

end SynchronousBinary.Tsirelson.ScalarTrace
