import SynchronousBinary.Tsirelson.WordDiagonal
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic

/-! Appendix A.1. Specializing the extended chain to d=9 makes the
return amplitude on the virtual edge vanish. In the rational basis
the opposite entry can still equal one. Block triangularity is enough
to remove all excursions from the restricted matrix products. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Matrix

def returnAmplitude (u v y : ℝ) : ℝ :=
  2 * (u^2 + v^2) - y^2 - ((u^2-v^2)/y)^2

theorem virtual_edge (a u v : ℝ) (hne : u ≠ v) :
    let b := (a+u-v)/9
    let y := b - site a b 8
    y = u-v ∧ (u^2-v^2)/y = u+v ∧ returnAmplitude u v y = 0 := by
  dsimp only
  have he : (a+u-v)/9 - site a ((a+u-v)/9) 8 = u-v := by
    norm_num [site]
    ring
  have hd : (u^2-v^2)/(u-v) = u+v := by
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    ring
  rw [he, returnAmplitude, hd]
  exact ⟨rfl, rfl, by ring⟩

section Matrix
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- All products of the two matchings and diagonal terms, including
the ordered pairs HG and GH in the field. -/
theorem restricted_words {α : Type*}
    (A : α → Matrix ι ι ℝ) (B : α → Matrix ι κ ℝ) (D : α → Matrix κ κ ℝ)
    (w : List α) :
    ∃ U : Matrix ι κ ℝ, (w.map (fun i => fromBlocks (A i) (B i) 0 (D i))).prod =
      fromBlocks (w.map A).prod U 0 (w.map D).prod := by
  induction w with
  | nil => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | cons i w ih =>
    obtain ⟨U,hU⟩ := ih
    refine ⟨A i * U + B i * (w.map D).prod, ?_⟩
    simp only [List.map_cons, List.prod_cons, hU, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem virtual_walks {α : Type*} (a u v : ℝ) (hne : u ≠ v)
    (A : α → Matrix (Fin 9) (Fin 9) ℝ) (B : α → Matrix (Fin 9) κ ℝ)
    (C : α → Matrix κ (Fin 9) ℝ) (D : α → Matrix κ κ ℝ)
    (w : List α) :
    let b := (a+u-v)/9
    let s := returnAmplitude u v (b - site a b 8)
    (w.map (fun i => fromBlocks (A i) (B i) (s • C i) (D i))).prod.toBlocks₁₁ =
      (w.map A).prod := by
  dsimp only
  rw [(virtual_edge a u v hne).2.2]
  simp only [zero_smul]
  obtain ⟨U,hU⟩ := restricted_words A B D w
  rw [hU, toBlocks_fromBlocks₁₁]

end Matrix
end SynchronousBinary.Tsirelson.Word
