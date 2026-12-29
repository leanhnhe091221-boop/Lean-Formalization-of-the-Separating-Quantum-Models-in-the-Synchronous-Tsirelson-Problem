import SynchronousBinary.Tsirelson.ScalarSecond
import SynchronousBinary.Tsirelson.FiveModels
import SynchronousBinary.Tsirelson.ThresholdPhysical

/-! The input at the end of §10.1, with the quantifiers supplied by
arithmetic specialization on each line in Proposition 9.2. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ComplexOrder Topology
open Threshold.Physical

def SecondData (k n : ℕ) (K : ℝ) (R : Threshold.Physical.Table) : Prop :=
  ∃ (c a : Fin 7 → ℝ) (E : Option (Fin 5) → Option (Fin 5) → ℝ),
    (∀ i j, R i j = R j i) ∧ 0 < c 0 ∧ (∀ i, i ≠ 0 → c i < 0) ∧
    GoodRatio k n K |c 1| |c 5| ∧ GoodRatio k n K |c 0| |c 6| ∧
    (∀ i, E i i = 0) ∧ SecondTransfer FaceModel c a (d R) (z R) E

def Lines (R : Threshold.Physical.Table) : Prop :=
  (∀ i j, R i j = R j i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (K : ℝ), ∃ᶠ n : ℕ in atTop,
      ∃ R' : Threshold.Physical.Table, (∀ i j, |R' i j - R i j| ≤ ε) ∧ SecondData k n K R'

end SynchronousBinary.Tsirelson.Word.Force
