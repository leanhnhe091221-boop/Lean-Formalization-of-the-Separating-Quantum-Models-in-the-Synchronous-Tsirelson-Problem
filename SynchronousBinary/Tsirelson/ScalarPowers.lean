import SynchronousBinary.Tsirelson.ScalarPowerMoments
import SynchronousBinary.Tsirelson.WordSwap

/-! ## Lemma 8.2 on the actual reconstructed column -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
namespace Pure
open Finset
variable {A I : Type*} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [DecidableEq I]
open _root_.SynchronousBinary.Tsirelson.Word
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]
variable (F : Frame c H η A) (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)


include top only in
/-- The formula holds without any symmetry assumptions on the arrays.
Labels unused at the boundary have exponent zero and zero column. -/
theorem frame_score (σ : A →ₗ[ℝ] ℝ) (unit : σ F.e = 1)
    (cyc : ∀ a b, σ (a*b) = σ (b*a)) (hr : 0 < r)
    (M R : I → I → ℝ) (diag : ∀ i, R i i = 0) (f : I → ℝ) :
    let a := below c H
    let P := prefixes c F.hc H p top
    let U := powerColumn F p
    cornerScore (r • σ) (F.W r) M R f = constantTerm r a M f + r^3 *
      cornerScore σ U (replaceDiag (fun i => p i * M i i) M) (offDiag R) (ell r a P M f) := by
  intro a P U
  have hc (i : I) : (P i).card = p i := prefixes_card _ _ _ _ _ _
  have common : ∀ i j, i ≠ j → (P i ∩ P j).card = 1 ∨ U i = 0 ∨ U j = 0 := by
    intro i j ne
    by_cases hi : p i = 0
    · exact Or.inr (Or.inl (if_pos hi))
    by_cases hj : p j = 0
    · exact Or.inr (Or.inr (if_pos hj))
    exact Or.inl (prefixes_inter c F.hc H p top i j ne hi hj)
  rw [replaceDiag_score]
  simp_rw [← hc]
  let b := fun i j => M i j * mixed a P i j * σ (X U i)
  let q := fun i j => if i = j then (P i).card * M i i * σ (X U i ^ 2)
              else M i j * σ (X U i * X U j) + R i j * σ (Y U i * Y U j)
  have pair (i j : I) :
      M i j * (r • σ) (X (F.W r) i * X (F.W r) j) +
      R i j * (r • σ) (Y (F.W r) i * Y (F.W r) j) =
      r^3 * M i j * (∑ u, a i u * a j u) +
        r^3 * ((b i j + M i j * mixed a P j i * σ (X U j)) + q i j) := by
    rw [frame_outer F p top only σ unit cyc hr]
    change M i j * (r^3 * ((∑ u, a i u * a j u) + mixed a P i j * σ (X U i) + mixed a P j i * σ (X U j) + (P i ∩ P j).card * σ (X U i * X U j))) + _ = _
    unfold b q
    by_cases h : i = j
    · subst j
      simp only [if_true, inter_self, sq,diag,zero_mul,add_zero]
      ring
    · rw [if_neg h, frame_inner F p top only σ cyc hr i j h]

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
      f i * (r • σ) (X (F.W r) i) =
      r^2 * f i * (∑ u, a i u) + r^3 * ((P i).card * f i / r * σ (X U i)) := by
    rw [frame_linear F p top only σ unit cyc hr, hc]
    dsimp only [a,U]
    field_simp
  unfold cornerScore constantTerm
  simp_rw [lin, pair]
  have cross' := cross
  simp only [Finset.sum_add_distrib, add_mul] at cross'
  simp only [ell, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold q
  linear_combination r^3 * cross'


end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
