import SynchronousBinary.Tsirelson.ThresholdPositions

/-! The eight physical labels, and cancellation of row/column shifts in (10.8). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word
open scoped ComplexOrder

namespace Physical
abbrev Table := Fin 8 → Fin 8 → ℝ
def tag (i : Fin 5) : Fin 8 := ⟨i.val+1, by omega⟩
variable (R : Table)
def U (a b : Fin 8) := R a b - R a 7 - R 7 b
def d (i j : Fin 5) := U R (tag i) (tag j) - U R (tag i) 6 - U R 6 (tag j)
def z (i : Fin 5) := U R (tag i) 0 - U R (tag i) 6 - U R 6 0
def C (i j : Fin 5) := d R i j - z R i - z R j + z R 4
def t (i : Fin 5) := z R 4 - z R i
@[simp] theorem filler : t R 4 = 0 := sub_self _

lemma d_expand (i j : Fin 5) :
    d R i j = R (tag i) (tag j) - R (tag i) 6 - R 6 (tag j) + (R 6 7 + R 7 6) := by
  unfold d U
  ring
lemma z_expand (i : Fin 5) :
    z R i = R (tag i) 0 - R (tag i) 6 - R 6 0 + (R 6 7 + R 7 6) := by
  unfold z U
  ring

lemma t_expand (i : Fin 5) :
    t R i = R (tag 4) 0 - R (tag i) 0 + R (tag i) 6 - R (tag 4) 6 := by
  simp only [t, z_expand]
  ring

lemma C_expand (i j : Fin 5) :
    C R i j = R (tag i) (tag j) - R (tag i) 0 - R (tag j) 0 +
      R (tag 4) 0 + R 6 0 - R (tag 4) 6 + R (tag j) 6 - R 6 (tag j) := by
  simp only [C, z_expand, d_expand]
  ring

lemma tag_ne_zero (i : Fin 5) : tag i ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero i.val (congrArg Fin.val h)
lemma tag_ne_diamond (i : Fin 5) : tag i ≠ 6 := by
  change ¬tag i = 6
  simp only [tag, Fin.ext_iff]
  omega
lemma tag_injective : Function.Injective tag := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

/-- Only the off-diagonal entries occur in the interaction score. -/
lemma gauge (S : Table) (r c : Fin 8 → ℝ)
    (h : ∀ a b, a ≠ b → R a b = S a b + r a + c b) :
    (∀ i j, i ≠ j → C R i j = C S i j) ∧ t R = t S := by
  constructor
  · intro i j hij
    rw [C_expand, C_expand, h _ _ (tag_injective.ne hij), h _ _ (tag_ne_zero i),
      h _ _ (tag_ne_zero j), h _ _ (tag_ne_zero 4), h 6 0 (by decide),
      h _ _ (tag_ne_diamond 4), h _ _ (tag_ne_diamond j), h _ _ (tag_ne_diamond j).symm]
    ring
  · funext i
    rw [t_expand, t_expand, h _ _ (tag_ne_zero 4), h _ _ (tag_ne_zero i),
      h _ _ (tag_ne_diamond i), h _ _ (tag_ne_diamond 4)]
    ring

/-- Symmetric forms evaluated on two columns. -/
def W (a b c x y u v : ℝ) := a*x*u + b*(x*v+y*u) + c*y*v
def kernel (a b c : ℝ) (x y : Fin 8 → ℝ) : Table :=
  fun i j => W a b c (x i) (y i) (x j) (y j)
def parabola (a b c x y : ℝ) := W a b c x (x^2) y (y^2)
def parabolic (a b c : ℝ) (x : Fin 8 → ℝ) := kernel a b c x (fun i => x i ^ 2)

lemma kernel_symm (a b c : ℝ) (x y : Fin 8 → ℝ) (i j : Fin 8) :
    kernel a b c x y i j = kernel a b c x y j i := by unfold kernel W; ring

lemma kernel_C (a b c : ℝ) (x y : Fin 8 → ℝ) (i j : Fin 5) :
    C (kernel a b c x y) i j =
      W a b c (x (tag i)-x 0) (y (tag i)-y 0) (x (tag j)-x 0) (y (tag j)-y 0) -
      W a b c (x (tag 4)-x 0) (y (tag 4)-y 0) (x 6-x 0) (y 6-y 0) := by
  rw [C_expand]
  unfold kernel W
  ring

lemma kernel_t (a b c : ℝ) (x y : Fin 8 → ℝ) (i : Fin 5) :
    t (kernel a b c x y) i =
      W a b c (x (tag i)-x (tag 4)) (y (tag i)-y (tag 4)) (x 6-x 0) (y 6-y 0) := by
  rw [t_expand]
  unfold kernel W
  ring

end Physical
end SynchronousBinary.Tsirelson.Threshold
