import SynchronousBinary.Tsirelson.WordGeneratorCoordinates
import SynchronousBinary.Tsirelson.WordRotation

/-! The concrete lift meets the rotation hypotheses in (9.9). -/
namespace SynchronousBinary.Tsirelson.Word.Generator
open Matrix

theorem rules {n : ℕ} (w : Rigid.Weights n) : Rotation.Rules w (T w) where
  unit := fun i {_ _} hab => T_single w i hab
  left := left_diagonal w
  lift X hX := by
    simpa only [hX,zero_div,zero_smul,sub_zero] using! T_lift w X
  zero := T_one w

end SynchronousBinary.Tsirelson.Word.Generator
