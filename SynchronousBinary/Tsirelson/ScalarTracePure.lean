import SynchronousBinary.Tsirelson.ScalarTrace

/-! ## Pure-power score transfer, Lemma 8.2
The traces are computed in the word coordinates in which the lower
blocks of X are scalar plus a prefix contribution. Off-diagonal Y
products vanish on the lower levels. The top Y blocks are the
compressions to the initial space of the column of Q. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace.Pure
open Finset
variable {A I K : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

section Prefix
variable [DecidableEq K]

def onPath (P : I → Finset K) (i : I) (u : K) : ℝ := if u ∈ P i then 1 else 0

variable [Fintype K]
lemma path_count (P : I → Finset K) (i : I) :
    (∑ u, onPath P i u) = ((P i).card : ℝ) := by
  simp [onPath]

lemma path_overlap (P : I → Finset K) (i j : I) :
    (∑ u, onPath P i u * onPath P j u) = ((P i ∩ P j).card : ℝ) := by
  rw [← path_count (fun _ : Unit => P i ∩ P j) ()]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hi : u ∈ P i <;> by_cases hj : u ∈ P j <;> simp [onPath, hi, hj]

/-- The lower blocks of X with their factor r. -/
def outer (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (U : I → A) (i : I) (u : K) :=
  r • (a i u • (1 : A) + onPath P i u • X U i)

def mixed (a : I → K → ℝ) (P : I → Finset K) (i j : I) : ℝ :=
  ∑ u, onPath P i u * a j u

theorem outer_linear (σ : A →ₗ[ℝ] ℝ) (hσ : σ 1 = 1)
    (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (U : I → A) (i : I) :
    r * (∑ u, σ (outer r a P U i u)) =
      r^2 * ((∑ u, a i u) + (P i).card * σ (X U i)) := by
  simp only [outer, map_smul, smul_eq_mul, map_add, hσ, mul_one, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, path_count]
  ring

omit [StarRing A] in
lemma expand (σ : A →ₗ[ℝ] ℝ) (hσ : σ 1 = 1)
    (r a b x y : ℝ) (X₁ X₂ : A) :
    σ ((r • (a • (1 : A) + x • X₁)) * (r • (b • (1 : A) + y • X₂))) =
    r^2 * (a * b + (x * b) * σ X₁ + (y * a) * σ X₂ + (x * y) * σ (X₁ * X₂)) := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    map_add, map_smul, smul_eq_mul, hσ]
  ring

theorem outer_pair (σ : A →ₗ[ℝ] ℝ) (hσ : σ 1 = 1)
    (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (U : I → A) (i j : I) :
    r * (∑ u, σ (outer r a P U i u * outer r a P U j u)) =
    r^3 * ((∑ u, a i u * a j u) + mixed a P i j * σ (X U i) +
      mixed a P j i * σ (X U j) + (P i ∩ P j).card * σ (X U i * X U j)) := by
  simp only [outer, expand σ hσ, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, path_overlap, mixed]
  ring

end Prefix

section Inner
variable [Fintype K]

/-- Y has orthogonal lower blocks and the top is represented in the
initial space of U. The equality on the right is also the Q-block formula. -/
theorem inner_pair (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (r : ℝ) (V : I → K → A) (U : I → A)
    (hV : ∀ i j, i ≠ j → ∀ u, V i u * V j u = 0)
    (i j : I) (ne : i ≠ j) :
    r * ((∑ u, σ (V i u * V j u)) +
      σ ((r • Y U i) * (r • Y U j))) =
      r^3 * σ (blocks U i j * blocks U j i) := by
  simp only [hV i j ne, map_zero, Finset.sum_const_zero, zero_add, smul_mul_assoc,
    mul_smul_comm, map_smul, smul_eq_mul, (trace_moments σ cyc U i j).2.2]
  ring

end Inner


section Score
variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The part independent of the top projection. -/
def constantTerm (r : ℝ) (a : I → K → ℝ) (M : I → I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ i, (r^2 * f i * (∑ u, a i u) + ∑ j, r^3 * M i j * ∑ u, a i u * a j u)

/-- The free coefficient on the i-th top variable. -/
def ell (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (M : I → I → ℝ) (f : I → ℝ) (i : I) : ℝ :=
  (P i).card * f i / r + ∑ j, (M i j + M j i) * mixed a P i j

omit [DecidableEq I] in
lemma ell_increment (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (M : I → I → ℝ) (f g : I → ℝ) (i : I) :
    ell r a P M (f + g) i - ell r a P M f i = (P i).card * g i / r := by
  simp only [ell, Pi.add_apply]
  ring

omit [DecidableEq I] in
lemma unused_label (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (M : I → I → ℝ) (f : I → ℝ) (i : I) (empty : P i = ∅) :
    ell r a P M f i = 0 := by
  simp [ell, mixed, onPath, empty]

/-- Expression (8.5) evaluated on the lower and top blocks. -/
def score (σ : A →ₗ[ℝ] ℝ) (r : ℝ) (a : I → K → ℝ) (P : I → Finset K)
    (V : I → K → A) (U : I → A) (M R : I → I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ i, (f i * (r * ∑ u, σ (outer r a P U i u)) +
    ∑ j, (M i j * (r * ∑ u, σ (outer r a P U i u * outer r a P U j u)) +
      if i = j then 0 else R i j * (r * ((∑ u, σ (V i u * V j u)) +
        σ ((r • Y U i) * (r • Y U j))))))

set_option maxHeartbeats 1000000 in
/-- Direct transfer for arbitrary real coefficient arrays, including labels
with no path (the initial column must vanish at these labels). -/
theorem score_transfer (σ : A →ₗ[ℝ] ℝ) (hσ : σ 1 = 1)
    (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (r : ℝ) (hr : r ≠ 0) (a : I → K → ℝ) (P : I → Finset K)
    (V : I → K → A) (U : I → A)
    (hV : ∀ i j, i ≠ j → ∀ u, V i u * V j u = 0)
    (common : ∀ i j, i ≠ j → (P i ∩ P j).card = 1 ∨ U i = 0 ∨ U j = 0)
    (M R : I → I → ℝ) (f : I → ℝ) :
    score σ r a P V U M R f = constantTerm r a M f + r^3 *
      ∑ i, (ell r a P M f i * σ (X U i) +
        ∑ j, if i = j then (P i).card * M i i * σ (X U i ^ 2)
              else M i j * σ (X U i * X U j) + R i j * σ (Y U i * Y U j)) := by
  let b := fun i j => M i j * mixed a P i j * σ (X U i)
  let q := fun i j => if i = j then (P i).card * M i i * σ (X U i ^ 2)
              else M i j * σ (X U i * X U j) + R i j * σ (Y U i * Y U j)
  have pair (i j : I) :
      M i j * (r * ∑ u, σ (outer r a P U i u * outer r a P U j u)) +
      (if i = j then 0 else R i j * (r * ((∑ u, σ (V i u * V j u)) +
        σ ((r • Y U i) * (r • Y U j))))) =
      r^3 * M i j * (∑ u, a i u * a j u) +
        r^3 * ((b i j + M i j * mixed a P j i * σ (X U j)) + q i j) := by
    rw [outer_pair σ hσ]
    unfold b q
    by_cases h : i = j
    · subst j
      simp only [if_true, inter_self, sq]
      ring
    · rw [if_neg h, if_neg h, inner_pair σ cyc r V U hV i j h,
        ← (trace_moments σ cyc U i j).2.2]
      rcases common i j h with hv | hv | hv
      · rw [hv, Nat.cast_one]; ring
      · simp only [X, hv, zero_mul, map_zero]; ring
      · simp only [X, hv, zero_mul, mul_zero, map_zero]; ring
  have cross :
      (∑ i, ∑ j, (b i j + M i j * mixed a P j i * σ (X U j))) =
      ∑ i, (∑ j, (M i j + M j i) * mixed a P i j) * σ (X U i) := by
    simp only [b, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have lin (i : I) :
      f i * (r * ∑ u, σ (outer r a P U i u)) =
      r^2 * f i * (∑ u, a i u) + r^3 * ((P i).card * f i / r * σ (X U i)) := by
    rw [outer_linear σ hσ]
    field_simp
  unfold score constantTerm
  simp_rw [lin, pair]
  have cross' := cross
  simp only [Finset.sum_add_distrib, add_mul] at cross'
  simp only [ell, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold q
  linear_combination r^3 * cross'

end Score

end SynchronousBinary.Tsirelson.ScalarTrace.Pure
