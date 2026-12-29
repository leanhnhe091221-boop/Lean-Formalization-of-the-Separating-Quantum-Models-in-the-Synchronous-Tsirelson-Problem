import SynchronousBinary.Tsirelson.Word

/-! At the diagonal field, the alternating partial sums of (9.10) give
(9.11). The three matched-pair derivatives in (9.12) span the symmetric
forms in the two reciprocal coordinates. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

def site (a b : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then a - j*b else (j+1:ℝ)*b - a

def edge (a b c : ℝ) (j : ℕ) : ℝ :=
  (if j % 2 = 0 then -1 else 1) *
    ((2 * site a b j - c) + (2 * site a b (j+1) - c))

theorem edge_value (a b c : ℝ) (j : ℕ) :
    edge a b c j = if j % 2 = 0 then 2*c - 4*b else -2*c := by
  unfold edge site
  by_cases hj : j % 2 = 0
  · have hj' : (j + 1) % 2 ≠ 0 := by omega
    rw [if_pos hj, if_pos hj, if_neg hj', if_pos hj, Nat.cast_succ]
    ring
  · have hj' : (j + 1) % 2 = 0 := by omega
    rw [if_neg hj, if_neg hj, if_pos hj', if_neg hj, Nat.cast_succ]
    ring

theorem edge_sum (a b c : ℝ) (j : ℕ) :
    ∑ k ∈ range j, edge a b c k =
      if j % 2 = 0 then -2*j*b else 2*c - 2*(j+1:ℝ)*b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, edge_value]
    by_cases hj : j % 2 = 0
    · have hj' : (j + 1) % 2 ≠ 0 := by omega
      rw [if_pos hj, if_pos hj, if_neg hj', Nat.cast_succ]
      ring
    · have hj' : (j + 1) % 2 = 0 := by omega
      rw [if_neg hj, if_neg hj, if_pos hj', Nat.cast_succ]
      ring

def diagonalGap (a b c : ℝ) (j : ℕ) :=
  (site a b j ^ 2 - c * site a b j) - (a^2 - c*a)

theorem diagonal_gap (a b c : ℝ) (j : ℕ) :
    diagonalGap a b c j = (a - site a b j) * (c - a - site a b j) := by
  unfold diagonalGap
  ring

theorem diagonal_ratio (a b c : ℝ) (j : ℕ) (hj : diagonalGap a b c j ≠ 0) :
    (∑ k ∈ range j, edge a b c k) / diagonalGap a b c j =
      if j % 2 = 0 then -2 / (c - a - site a b j) else 2 / (a - site a b j) := by
  rw [edge_sum, diagonal_gap] at *
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hj
  by_cases he : j % 2 = 0
  · rw [if_pos he, if_pos he]
    field_simp
    rw [site, if_pos he]; ring
  · rw [if_neg he, if_neg he]
    field_simp
    rw [site, if_neg he]; ring

/-- Bounds sufficient for the strict sign choices in Proposition 9.2(ii). -/
theorem diagonal_signs (a b : ℝ) (j : ℕ) (ha : a ≤ 3)
    (hlo : -a ≤ site a b j) (hhi : site a b j < a) :
    let q := (∑ k ∈ range j, edge a b 100 k) / diagonalGap a b 100 j
    if j % 2 = 0 then -1/30 < q ∧ q < 0 else 1/3 ≤ q := by
  have h₁ : 0 < a - site a b j := by linarith
  have h₂ : 0 < 100 - a - site a b j := by linarith
  have hg : diagonalGap a b 100 j ≠ 0 := by
    rw [diagonal_gap]
    exact (mul_pos h₁ h₂).ne'
  dsimp only
  rw [diagonal_ratio a b 100 j hg]
  split
  · constructor
    · rw [lt_div_iff₀ h₂]; linarith
    · exact div_neg_of_neg_of_pos (by norm_num) h₂
  · rw [le_div_iff₀ h₁]; linarith

theorem divided_difference (x y c : ℝ) (h : x ≠ y) :
    ((x^2 - c*x) - (y^2 - c*y))/(x-y) = ((2*x-c)+(2*y-c))/2 := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  ring

/-- Add the direct variation of H, G, HG+GH to the common rotation term. -/
theorem matched_variations (b h g x y : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hbx : b-x ≠ 0) (hby : b-y ≠ 0) (hxy : x ≠ y) :
    let Hx := h/x
    let Hy := h/y
    let Gx := g/(b-x)
    let Gy := g/(b-y)
    (Hx-Hy)/(x-y) = -h * (1/x) * (1/y) ∧
    (Gx-Gy)/(x-y) - 2 * ((Gx-Gy)/(x-y)) = -g * (1/(b-x)) * (1/(b-y)) ∧
    (2*Hx*Gx-2*Hy*Gy)/(x-y) - 2*(Hx+Hy)*((Gx-Gy)/(x-y)) =
      2*(Hx*Gy-Hy*Gx)/(x-y) ∧
    2*(Hx*Gy-Hy*Gx)/(x-y) =
      -(2*h*g/b) * (1/x+1/(b-x)) * (1/y+1/(b-y)) := by
  have hd := sub_ne_zero.mpr hxy
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- Coefficients for an arbitrary real symmetric two-by-two form. -/
theorem all_bilinear_forms (b h g A B C : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0) :
    ∃ u v z : ℝ, ∀ p q r s : ℝ,
      u * (-h * p * r) + v * (-g * q * s) + z * (-(2*h*g/b) * (p+q) * (r+s)) =
        A*p*r + B*(p*s + q*r) + C*q*s := by
  refine ⟨(B-A)/h, (B-C)/g, -b*B/(2*h*g), ?_⟩
  intro p q r s
  field_simp
  ring

end SynchronousBinary.Tsirelson.Word
