import SynchronousBinary.Tsirelson.WeightedHornMore
import SynchronousBinary.Tsirelson.WeightedInfimumApplications

/-! The triangle case is equivalent to the law problem for a pair and its sum.
Test the cost on X,Y,-X-Y. Any competitor of no greater cost must itself
have zero sum, since the trace of its squared sum is nonpositive. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter VonNeumannProjection
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem triangle_square {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (X : Fin 3 → A) :
    (τ ((X 0 + X 1 + X 2)^2)).re =
      (∑ i, (τ (X i ^ 2)).re) + 2 * cost τ (fun _ => 1) X := by
  simp only [cost, Fin.sum_univ_three, show (0:Fin 3)+1=1 by rfl,
    show (1:Fin 3)+1=2 by rfl, show (2:Fin 3)+1=0 by rfl,
    pow_two, add_mul, mul_add, map_add, Complex.add_re, one_mul,
    ht (X 1) (X 0), ht (X 2) (X 1), ht (X 2) (X 0)]
  ring

/-- The implication works for arbitrary self-adjoint elements and even
for a normalized tracial state on an abstract C*-algebra. -/
theorem law_pair_of_triangle (h : CycleTransfer (fun _ : Fin 3 => 1))
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (h₁ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (u v : MQ d),
      IsSelfAdjoint u ∧ IsSelfAdjoint v ∧
      (∀ k : ℕ, (utrace d hd (u^k)).re = (τ (x^k)).re) ∧
      (∀ k : ℕ, (utrace d hd (v^k)).re = (τ (y^k)).re) ∧
      (∀ k : ℕ, (utrace d hd ((u+v)^k)).re = (τ ((x+y)^k)).re) := by
  let X : Fin 3 → A := ![x,y,-(x+y)]
  have hX (i : Fin 3) : IsSelfAdjoint (X i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact (hx.add hy).neg
  have hx0 : X 0 + X 1 + X 2 = 0 := add_neg_cancel _
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := cycle_from_cstar h τ h₁ ht X hX
  let Z := Y 0 + Y 1 + Y 2
  have hz : IsSelfAdjoint Z := ((hY 0).add (hY 1)).add (hY 2)
  have he : (utrace d hd (star Z * Z)).re ≤ 0 := by
    rw [hz.star_eq, ← pow_two]
    unfold Z
    rw [triangle_square _ (matrixUltratrace_mul_comm d hd (hyperfilter ℕ))]
    have h0 := triangle_square τ.toLinearMap ht X
    rw [hx0, zero_pow (by decide : 2 ≠ 0), map_zero, Complex.zero_re] at h0
    have h2 : (∑ i, (utrace d hd (Y i ^ 2)).re) = ∑ i, (τ.toLinearMap (X i ^ 2)).re :=
      Finset.sum_congr rfl fun i _ => hl i 2
    rw [h2, h0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hz0 : Z = 0 := by
    apply (matrixUltratrace_faithful d hd (hyperfilter ℕ) Z).mp
    exact Complex.ext (le_antisymm he (matrixUltratrace_gram_nonneg _ hd _ Z))
      (matrixUltratrace_gram_im _ hd _ Z)
  have hsum : Y 0 + Y 1 = -Y 2 := eq_neg_of_add_eq_zero_left hz0
  refine ⟨d,hd,Y 0,Y 1,hY 0,hY 1,hl 0,hl 1,fun k => ?_⟩
  rw [hsum, show x + y = -X 2 from (neg_neg (x+y)).symm]
  rcases Nat.even_or_odd k with he|ho
  · rw [he.neg_pow, he.neg_pow]
    exact hl 2 k
  · rw [ho.neg_pow, ho.neg_pow, map_neg, map_neg, Complex.neg_re, Complex.neg_re]
    exact congrArg Neg.neg (hl 2 k)

theorem horn_pair_iff_triangle : HornPair ↔ CycleTransfer (fun _ : Fin 3 => 1) := by
  refine ⟨triangle_of_horn,?_⟩
  intro h H _ _ _ N τ h₁ ht _ _ _ x y
  exact law_pair_of_triangle h τ h₁ ht x.X_sa y.X_sa

theorem horn_pair_iff_infima (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    HornPair ↔ SameInfima (cycleObjective w) :=
  horn_pair_iff_triangle.trans ((cycle_odd_weights (by decide : Odd 3) w hw).symm.trans
    (cycle_infimum_iff w))

end SynchronousBinary.Tsirelson.Weighted
