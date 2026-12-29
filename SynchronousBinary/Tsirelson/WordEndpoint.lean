import SynchronousBinary.Tsirelson.WordBase
import SynchronousBinary.Tsirelson.WordJet
import SynchronousBinary.Tsirelson.WordGeneratorSpectral
import SynchronousBinary.Tsirelson.WordBilinear

/-! The actual polarized coefficients at the base point of the inverse chart. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Threshold.Physical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {w : Weights n} {T : Gen n}

@[simp] lemma rot_one (a b : Site n) : rot 1 a b = unitAt a b := by simp [rot]

lemma N_base (h : Rules w T) {a b : Site n} (hab : a ≠ b) :
    N (B w T (base w)) 1 a b = w.x a + w.x b - 100 := by
  rw [N,rot_one,rot_one,B_apply,B_apply,unit_right h hab.symm,unit_right h hab,
    unitAt,unitAt,single_apply_same,single_apply_same]
  ring

theorem M_site (h : Rules w T) {a : Site n} (ha : a ≠ 0) :
    M (B w T (base w)) 1 0 a a =
      ∑ k ∈ Finset.range a.val, Word.edge w.a w.b 100 k := by
  have hx := raw_diagonal h a
  change B w T (base w) (unitAt a a - unitAt 0 0) (unitAt a a - unitAt 0 0) = _ at hx
  rw [M,if_pos rfl,N_base h ha,← diagonalM_trace w a ha]
  rw [← hx]
  simp only [H,rot_one,map_sub,LinearMap.sub_apply]
  ring

theorem M_base (h : Rules w T) {j : Fin 8 → ℕ} (hj : Legal (dim n) j) (i : Fin 8) :
    M (B w T (base w)) 1 0 (Rigid.position hj i) (Rigid.position hj i) = diagonalM w j i :=
  M_site h (position_ne hj i)

theorem R_base (h : Rules w T) {a b : Site n} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    R (B w T (base w)) 1 0 a b = 100 - 2*w.x 0 := by
  rw [R,if_neg hab,N_base h hab,N_base h ha,N_base h hb.symm]
  ring

end SynchronousBinary.Tsirelson.Word.Rotation
