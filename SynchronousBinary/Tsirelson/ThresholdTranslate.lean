import SynchronousBinary.Tsirelson.ThresholdParabola

/-! Translate the origin and absorb the induced linear shear into the symmetric form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Finset Positions
open scoped ComplexOrder

namespace Physical

theorem shifted_form (a b c s u v : ℝ) :
    parabola (a*s^2 + 4*b*s^3 + 4*c*s^4) (b*s^3 + 2*c*s^4) (c*s^4) u v =
    let x := s*(u+1)
    let y := s*(v+1)
    let A := a*s^2 + 4*b*s^3 + 4*c*s^4
    let B := b*s^3 + 2*c*s^4
    let D := c*s^4
    parabola a b c x y + parabola A B D u (-1) +
      (parabola A B D (-1) v - Physical.parabola A B D (-1) (-1)) := by
  dsimp only
  unfold parabola W
  ring

theorem PhysicalInput.translated (h : PhysicalInput) {x : Fin 8 → ℝ}
    (hz : x 0 = 0) (hp : ∀ i, i ≠ 0 → 0 < x i) (a b c : ℝ) :
    Good (parabolic a b c x) := by
  let L := 1 + ∑ i, 2 / x i
  have hn (i : Fin 8) : 0 ≤ 2 / x i := by
    by_cases hi : i = 0
    · simp [hi, hz]
    exact div_nonneg (by norm_num) (hp i hi).le
  have hl : 0 < L := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hn i)
  let u := fun i => L * x i - 1
  have hu : u 0 = -1 := by simp [u, hz]
  have hp' (i : Fin 8) (hi : i ≠ 0) : 1 ≤ u i := by
    have hb : 2 / x i ≤ L := le_trans (single_le_sum (f := fun i => 2 / x i)
      (fun k _ => hn k) (mem_univ i)) (le_add_of_nonneg_left one_pos.le)
    unfold u
    linarith only [(div_le_iff₀ (hp i hi)).mp hb]
  let s := L⁻¹
  let A := a*s^2 + 4*b*s^3 + 4*c*s^4
  let B := b*s^3 + 2*c*s^4
  let D := c*s^4
  apply (h.parabola hu hp' A B D).gauge
    (fun i => Physical.parabola A B D (u i) (-1))
    (fun j => Physical.parabola A B D (-1) (u j) - Physical.parabola A B D (-1) (-1))
  intro i j _
  have e (k : Fin 8) : s * (u k + 1) = x k := by
    unfold s u
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  simpa only [e, parabolic, kernel, Physical.parabola, A, B, D] using shifted_form a b c s (u i) (u j)

def coordinates (x : Fin 4 → ℝ) (g d : ℝ) : Fin 8 → ℝ := ![0, x 0, x 1, x 2, x 3, g, d, 1]

theorem coordinates_positive {x : Fin 4 → ℝ} {g d : ℝ}
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d) :
    ∀ i, i ≠ 0 → 0 < coordinates x g d i := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hx 3
  · exact hg
  · exact hd
  · exact one_pos

lemma coordinates_tag (x : Fin 4 → ℝ) (g d : ℝ) (i : Fin 4) :
    coordinates x g d (tag i.castSucc) = x i := by fin_cases i <;> rfl

theorem parameters (a b c : ℝ) (x : Fin 4 → ℝ) (g d : ℝ) :
    let R := parabolic a b c (coordinates x g d)
    (∀ i j : Fin 4, C R i.castSucc j.castSucc = parabola a b c (x i) (x j) -
      parabola a b c g d) ∧
    ∀ i : Fin 4, t R i.castSucc = parabola a b c (x i) d - parabola a b c g d := by
  have e₀ : coordinates x g d 0 = 0 := rfl
  have eg : coordinates x g d (tag 4) = g := rfl
  have ed : coordinates x g d 6 = d := rfl
  dsimp only [parabolic]
  constructor
  · intro i j
    rw [kernel_C, coordinates_tag, coordinates_tag, e₀, eg, ed]
    simp [parabola]
  · intro i
    rw [kernel_t, coordinates_tag, e₀, eg, ed]
    unfold parabola W
    ring

end Physical
end SynchronousBinary.Tsirelson.Threshold
