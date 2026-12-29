import SynchronousBinary.Tsirelson.WeightedGap
import SynchronousBinary.Tsirelson.DualWitness

/-! The triangle case of Section 18.1. The external finite-factor Horn
input is isolated as the two-variable spectral approximation property
below. Only this implication is asserted here. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter VonNeumannProjection
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- Required consequence of the finite-factor Horn theorem. The laws of
two finite-spectrum elements and of their sum are matched simultaneously.
The comparison algebra is a tracial ultraproduct of full matrices. -/
def HornPair : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x) = 0 → x = 0) →
    NormalOnPositive N τ → (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ x y : Stair N.toStarSubalgebra,
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (u v : MQ d),
      IsSelfAdjoint u ∧ IsSelfAdjoint v ∧
      (∀ k : ℕ, (utrace d hd (u^k)).re = (τ (x.X^k)).re) ∧
      (∀ k : ℕ, (utrace d hd (v^k)).re = (τ (y.X^k)).re) ∧
      (∀ k : ℕ, (utrace d hd ((u+v)^k)).re = (τ ((x.X+y.X)^k)).re)

theorem triangle_cost {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (X : Fin 3 → A) :
    cost τ (fun _ => 1) X =
      ((τ ((X 0 + X 1)^2)).re - (τ (X 0 ^ 2)).re - (τ (X 1 ^ 2)).re) / 2 -
      (τ (X 2 * -(X 0 + X 1))).re := by
  simp only [cost, Fin.sum_univ_three, show (0:Fin 3)+1=1 by rfl,
    show (1:Fin 3)+1=2 by rfl, show (2:Fin 3)+1=0 by rfl,
    pow_two, add_mul, mul_add, mul_neg, map_add, map_neg, Complex.add_re, Complex.neg_re,
    one_mul, ht (X 1) (X 0), ht (X 2) (X 1)]
  ring

/-- The opposite-order coupling of the third coordinate gives a cost no
greater than the trial cost. Exact agreement of all three mixed moments
is unnecessary. -/
theorem triangle_of_horn (horn : HornPair) : CycleTransfer (fun _ : Fin 3 => 1) := by
  intro H _ _ _ N τ h₁ ht hf hno hfin
  apply (finite_tests_iff N τ h₁ (cycleObjective (fun _ : Fin 3 => 1))).mpr
  intro s
  obtain ⟨d,hd,u,v,hu,hv,lu,lv,ls⟩ := horn N τ h₁ ht hf hno hfin (s 0) (s 1)
  let U := hyperfilter ℕ
  let g := Dual.large d
  let hg (i : ℕ) := Dual.large_pos d i hd
  obtain ⟨F, hF⟩ := Dual.growing_map d hd U
  obtain ⟨R, θ, G, _, hdiff, hθ, htr, _, hn, hG⟩ :=
    exists_diffuse_matrix_ultraproduct_factor g hg U Nat.hyperfilter_le_atTop
      (Dual.large_grows d U hd Nat.hyperfilter_le_atTop)
  let a := G (F u)
  let b := G (F v)
  have ha : IsSelfAdjoint a := (hu.map F).map G
  have hb : IsSelfAdjoint b := (hv.map F).map G
  have la (k : ℕ) : (θ (a^k)).re = (τ ((s 0).X^k)).re := by
    unfold a
    rw [← map_pow, ← map_pow, hG, hF]
    exact lu k
  have lb (k : ℕ) : (θ (b^k)).re = (τ ((s 1).X^k)).re := by
    unfold b
    rw [← map_pow, ← map_pow, hG, hF]
    exact lv k
  have lab (k : ℕ) : (θ ((a+b)^k)).re = (τ (((s 0).X+(s 1).X)^k)).re := by
    unfold a b
    rw [← map_add, ← map_add, ← map_pow, ← map_pow, hG, hF]
    exact ls k
  have ln (k : ℕ) : (τ ((-((s 0).X+(s 1).X))^k)).re = (θ ((-(a+b))^k)).re := by
    rcases Nat.even_or_odd k with h|h
    · rw [h.neg_pow, h.neg_pow, lab]
    · rw [h.neg_pow, h.neg_pow, map_neg, map_neg, Complex.neg_re, Complex.neg_re, lab]
  obtain ⟨c, hc, lc, hcouple⟩ := Dual.monotone_coupling τ R θ h₁ ht hθ
    (positive_normality_implies_projection_normality R θ hn) hdiff
    _ _ _ ((s 0).X_sa.add (s 1).X_sa).neg (ha.add hb).neg ln (Dual.stair_steps N (s 2))
  let Y : Fin 3 → R.toStarSubalgebra := ![a,b,c]
  have hY (i : Fin 3) : IsSelfAdjoint (Y i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hL (i : Fin 3) (k : ℕ) : (θ ((Y i)^k)).re = (τ ((s i).X^k)).re := by
    fin_cases i
    · exact la k
    · exact lb k
    · exact (lc k).symm
  let Z (i : Fin 3) := G.symm (Y i)
  refine ⟨g,hg,Z,fun i => (hY i).map G.symm,?_,?_⟩
  · intro i k
    change (matrixUltratrace g hg U (G.symm (Y i) ^ k)).re = _
    rw [← hG, map_pow, G.apply_symm_apply]
    exact hL i k
  · have hcost : cost (utrace g hg) (fun _ => 1) Z = cost θ.toLinearMap (fun _ => 1) Y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change 1 * (matrixUltratrace g hg U (G.symm (Y i) * G.symm (Y (i+1)))).re = _
      rw [← hG, map_mul, G.apply_symm_apply, G.apply_symm_apply]
      rfl
    change cost (utrace g hg) (fun _ => 1) Z ≤ cost τ.toLinearMap (fun _ => 1) (fun i => (s i).X)
    rw [hcost, triangle_cost _ htr, triangle_cost _ ht]
    change ((θ ((a + b)^2)).re - (θ (a^2)).re - (θ (b^2)).re) / 2 -
      (θ (c * -(a+b))).re ≤ _
    rw [lab, la, lb]
    exact sub_le_sub_left hcouple _

theorem triangle_weighted_of_horn (horn : HornPair) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    CycleTransfer w :=
  (cycle_odd_weights (by decide : Odd 3) w hw).mpr (triangle_of_horn horn)

/-- Corollary 18.1, with the two remaining inputs isolated. -/
theorem cycle_classification (horn : HornPair) (h5 : ¬ C)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (CycleTransfer w ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → HasFiniteGap (cycleObjective w)) := by
  have lower (hne : n ≠ 3) (ho : Odd n) : 5 ≤ n := by
    obtain ⟨k,hk⟩ := ho
    omega
  refine ⟨⟨?_,?_⟩,fun hne ho => odd_cycle_gap ho (lower hne ho) w hw h5⟩
  · intro h
    by_cases he : Even n
    · exact Or.inr he
    left
    by_contra hne
    have ho := Nat.not_even_iff_odd.mp he
    exact odd_obstruction ho (lower hne ho) w hw h5 h
  · rintro (rfl | he)
    · exact triangle_weighted_of_horn horn w hw
    · exact even_cycle_transfer he w (fun i => (hw i).le)

end SynchronousBinary.Tsirelson.Weighted
