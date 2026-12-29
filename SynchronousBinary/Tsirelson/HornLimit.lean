import SynchronousBinary.Tsirelson.HornLimitSequence
import SynchronousBinary.Tsirelson.DualDecode

/-! A common affine rescaling turns any Hermitian pair into two terms
of a positive resolution of the identity. Its third term determines
the law of the sum. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Filter VonNeumannOrder
open scoped ComplexOrder CStarAlgebra MatrixOrder Matrix.Norms.L2Operator Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Dual.Clusters

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma unshift_add (a b t : ℝ) (u v : A) :
    unshift a t u + unshift b t v = unshift (a+b) t (u+v) := by
  simp only [unshift,affine,mul_add,neg_add,Complex.ofReal_add,add_smul,smul_add]
  abel

lemma last_complement {Y : Fin 3 → A} (h : ∑ i, Y i = 1) :
    affine 1 (-1) (Y 2) = Y 0 + Y 1 := by
  rw [Fin.sum_univ_three] at h
  simp only [affine,Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul]
  rw [←h]
  abel

lemma undo_sa [StarRing A] [StarModule ℂ A] {x : A} (hx : IsSelfAdjoint x) (c t : ℝ) :
    IsSelfAdjoint (unshift c t x) := by
  simp only [unshift,affine,IsSelfAdjoint,star_add,star_smul,Complex.star_def,
    Complex.conj_ofReal,star_one,hx.star_eq]

end Algebra

section Positive
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma nonneg_affine {x : A} (hx : IsSelfAdjoint x) {t c : ℝ} (ht : 0 < t)
    (h : t*‖x‖ ≤ c) : 0 ≤ affine c t x := by
  have hsa : IsSelfAdjoint (t • x) := (IsSelfAdjoint.all _).smul hx
  have hl := hsa.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one,norm_smul,Real.norm_of_nonneg ht.le] at hl
  have hc := smul_le_smul_of_nonneg_right h (show (0:A) ≤ 1 from zero_le_one)
  simpa only [affine,Complex.coe_smul,add_comm] using
    neg_le_iff_add_nonneg.mp ((neg_le_neg hc).trans hl)

theorem encode_pair {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ∃ (t : ℝ) (X : Fin 3 → A), 0 < t ∧ (∀ i, 0 ≤ X i) ∧ (∑ i, X i) = 1 ∧
      X 0 = affine (1/4) t x ∧ X 1 = affine (1/4) t y := by
  let K := ‖x‖ + ‖y‖ + 1
  have hk : 0 < K := by unfold K; positivity
  let t := (1/4:ℝ) / K
  have ht : 0 < t := by unfold t; positivity
  have hb (z : A) (hz : ‖z‖ ≤ K) : t * ‖z‖ ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hz ht.le).trans (le_of_eq (div_mul_cancel₀ _ hk.ne'))
  refine ⟨t,![affine (1/4) t x, affine (1/4) t y, affine (1/2) t (-(x+y))],ht,?_,?_,rfl,rfl⟩
  · intro i
    fin_cases i
    · exact nonneg_affine hx ht (hb x (by unfold K; linarith [norm_nonneg y]))
    · exact nonneg_affine hy ht (hb y (by unfold K; linarith [norm_nonneg x]))
    · exact nonneg_affine (hx.add hy).neg ht ((hb _ (by
        rw [norm_neg]
        unfold K
        linarith [norm_add_le x y])).trans (by norm_num))
  · rw [Fin.sum_univ_three]
    change affine (1/4) t x + affine (1/4) t y + affine (1/2) t (-(x+y)) = 1
    simp only [affine,Complex.coe_smul]
    module

end Positive

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Simultaneous marginal matching for two arbitrary self-adjoints and
their sum. Faithfulness, factoriality and normality are not required. -/
theorem pair_of_grid (h : GridApprox) (N : VonNeumannAlgebra H)
    (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ht : ∀ x y, τ (x*y) = τ (y*x))
    {x y : N.toStarSubalgebra} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (u v : MQ d),
      IsSelfAdjoint u ∧ IsSelfAdjoint v ∧
      (∀ k : ℕ, (utrace d hd (u^k)).re = (τ (x^k)).re) ∧
      (∀ k : ℕ, (utrace d hd (v^k)).re = (τ (y^k)).re) ∧
      (∀ k : ℕ, (utrace d hd ((u+v)^k)).re = (τ ((x+y)^k)).re) := by
  obtain ⟨t,X,ht',hX,hS,hx',hy'⟩ := encode_pair hx hy
  obtain ⟨d,hd,Y,hY,hU,hm⟩ := simplex_of_grid h N τ h1 ht X hX hS
  have hsum (k : ℕ) : (utrace d hd ((Y 0 + Y 1)^k)).re = (τ ((X 0 + X 1)^k)).re := by
    rw [←last_complement hU,←last_complement hS]
    exact affine_law (utrace d hd) τ.toLinearMap 1 (-1) (hm 2) k
  have undo {u : MQ d} {v : N.toStarSubalgebra}
      (hl : ∀ k : ℕ, (utrace d hd (u^k)).re = (τ (v^k)).re) (a : ℝ) (k : ℕ) :
      (utrace d hd ((unshift a t u)^k)).re = (τ ((unshift a t v)^k)).re :=
    affine_law (utrace d hd) τ.toLinearMap _ _ hl k
  refine ⟨d,hd,unshift (1/4) t (Y 0),unshift (1/4) t (Y 1),
    undo_sa (hY 0) _ _,undo_sa (hY 1) _ _,?_,?_,?_⟩
  · intro k
    rw [undo (hm 0),hx',unshift_shift _ _ ht']
  · intro k
    rw [undo (hm 1),hy',unshift_shift _ _ ht']
  · intro k
    rw [unshift_add,undo hsum,← unshift_add,hx',hy',unshift_shift _ _ ht',unshift_shift _ _ ht']

theorem horn_pair_of_grid (h : GridApprox) : HornPair := by
  intro H _ _ _ N τ h1 ht _ _ _ x y
  exact pair_of_grid h N τ h1 ht x.X_sa y.X_sa

end SynchronousBinary.Tsirelson.Weighted.Horn
