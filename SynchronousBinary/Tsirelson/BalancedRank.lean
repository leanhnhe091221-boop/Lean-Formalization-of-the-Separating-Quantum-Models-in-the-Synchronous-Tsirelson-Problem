import SynchronousBinary.Tsirelson.UnbalancedLimit
import SynchronousBinary.Tsirelson.Balanced
import SynchronousBinary.Tsirelson.BalancedCollinear
import SynchronousBinary.Tsirelson.BalancedPair
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! An elementary rank bound specific to four unit vectors. Split them
into two pairs. If neither pair spans, choose unit vectors orthogonal to
the respective pairs. The symmetrized product of the two linear forms
then gives a nontrivial perturbation preserving all diagonal entries. -/
noncomputable section
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace SynchronousBinary.Tsirelson
namespace Planar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (v : Fin 4 → H)

def cross (a b : H) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ⟪v i, a⟫ * ⟪v j, b⟫ + ⟪v i, b⟫ * ⟪v j, a⟫

lemma cross_eval (a b : H) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (cross v a b).mulVec x =
      2 * ⟪∑ i, x i • v i, a⟫ * ⟪∑ i, x i • v i, b⟫ := by
  rw [show ∀ A B : ℝ, 2 * A * B = A * B + B * A from fun A B => by ring]
  simp only [dotProduct, Matrix.mulVec, cross, Matrix.of_apply, Pi.star_apply, star_trivial,
    sum_inner, real_inner_smul_left, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cross_psd (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    (Matrix.gram ℝ v + t • cross v a b).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.gram_apply, cross, Matrix.of_apply, star_trivial, smul_eq_mul]
    rw [real_inner_comm (v i) (v j)]
    ring
  · intro x
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.star_dotProduct_gram_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, cross_eval, smul_eq_mul, real_inner_self_eq_norm_sq]
    let y := ∑ i, x i • v i
    have h₁ : |⟪y,a⟫| ≤ ‖y‖ := by simpa [ha] using abs_real_inner_le_norm y a
    have h₂ : |⟪y,b⟫| ≤ ‖y‖ := by simpa [hb] using abs_real_inner_le_norm y b
    have hc : |t * (2 * ⟪y,a⟫ * ⟪y,b⟫)| ≤ ‖y‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc
        _ ≤ (1 / 2) * (2 * ‖y‖ * ‖y‖) := by gcongr
        _ = _ := by ring
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp hc).1

lemma disjoint_forms {m : Moments (Fin 4)} (hm : m ∈ (D 4).extremePoints ℝ)
    (hd : ∀ i, m i i = 1 / 2) (hG : ∀ i j, 4 * m i j - 1 = ⟪v i, v j⟫)
    (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ∀ i, ⟪v i,a⟫ * ⟪v i,b⟫ = 0) (i j : Fin 4)
    (hi : ⟪v i,a⟫ ≠ 0) (hj : ⟪v j,b⟫ ≠ 0) : False := by
  let M (t : ℝ) : Moments (Fin 4) := fun p q => m p q + t * cross v a b p q / 4
  have mem (t : ℝ) (ht : |t| ≤ 1/2) : M t ∈ D 4 := by
    have diag (p : Fin 4) : M t p p = 1/2 := by
      dsimp only [M, cross, Matrix.of_apply]
      rw [hd, mul_comm ⟪v p,b⟫, h, zero_add, mul_zero, zero_div, add_zero]
    apply (balanced_mem_D_iff diag).mpr
    convert cross_psd v a b ha hb t ht using 1
    ext p q
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.gram_apply, smul_eq_mul, ← hG]
    ring
  have hseg : m ∈ openSegment ℝ (M (1/2)) (M (-1/2)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext p q
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he := congrFun (congrFun
    (hm.2 (mem (1/2) (by norm_num)) (mem (-1/2) (by norm_num)) hseg) i) j
  dsimp only [M, cross, Matrix.of_apply] at he
  rw [(mul_eq_zero.mp (h i)).resolve_left hi, zero_mul, add_zero] at he
  exact mul_ne_zero hi hj (by linarith only [he])

lemma normal_pair [FiniteDimensional ℝ H] (p q : Fin 4)
    (h : ¬ ∀ i, v i ∈ Submodule.span ℝ {v p, v q}) :
    ∃ a : H, ‖a‖ = 1 ∧ ⟪v p,a⟫ = 0 ∧ ⟪v q,a⟫ = 0 ∧ ∃ i, ⟪v i,a⟫ ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  let K := Submodule.span ℝ {v p, v q}
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) (v i)
  have hne : z ≠ 0 := by
    intro heq
    rw [heq, add_zero] at he
    exact hi (he.symm ▸ hy)
  have orth := (Submodule.mem_orthogonal K z).mp hz
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  refine ⟨‖z‖⁻¹ • z, ?_, ?_, ?_, i, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
  · rw [real_inner_smul_right, orth (v p) (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_right, orth (v q) (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_right, he, inner_add_left, orth y hy, zero_add, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (inv_ne_zero hnorm) (pow_ne_zero _ hnorm)

lemma pair_spans [FiniteDimensional ℝ H]
    {m : Moments (Fin 4)} (hm : m ∈ (D 4).extremePoints ℝ)
    (hd : ∀ i, m i i = 1 / 2) (hG : ∀ i j, 4 * m i j - 1 = ⟪v i, v j⟫) :
    ∃ p q, ∀ i, v i ∈ Submodule.span ℝ {v p, v q} := by
  by_contra hc
  obtain ⟨a,ha,ha₀,ha₁,i,hi⟩ := normal_pair v 0 1 (fun h => hc ⟨0,1,h⟩)
  obtain ⟨b,hb,hb₂,hb₃,j,hj⟩ := normal_pair v 2 3 (fun h => hc ⟨2,3,h⟩)
  apply disjoint_forms v hm hd hG a b ha hb _ i j hi hj
  intro p
  fin_cases p <;> simp [ha₀, ha₁, hb₂, hb₃]

lemma planar_three_lines {m : Moments (Fin 4)} (hm : m ∈ (D 4).extremePoints ℝ)
    (hd : ∀ i, m i i = 1 / 2) {x y : Fin 4 → ℝ}
    (hG : ∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) :
    ThreeLines x y := by
  have hu (i : Fin 4) : x i ^ 2 + y i ^ 2 = 1 := by
    nlinarith only [hd i, hG i i]
  by_cases hp : ∃ i j, x i * y j - y i * x j ≠ 0
  · obtain ⟨i,j,hij⟩ := hp
    let V (k : Fin 4) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x k, y k]
    let N (k : Fin 4) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y k, -x k]
    have inn (k l : Fin 4) : 4 * m k l - 1 = ⟪V k,V l⟫ := by
      simp [hG k l, V, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have norm (k : Fin 4) : ‖N k‖ = 1 := by
      have hn : ‖N k‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
        change y k * y k + (-x k) * (-x k) = 1
        nlinarith only [hu k]
      nlinarith only [hn, norm_nonneg (N k)]
    have dot (k l : Fin 4) : ⟪V k,N l⟫ = x k * y l - y k * x l := by
      simp [N, V, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    by_contra he
    apply disjoint_forms V hm hd inn (N j) (N i) (norm j) (norm i) _ i j
    · rw [dot]
      exact hij
    · rw [dot]
      intro h
      exact hij (by linarith only [h])
    · intro k
      rw [dot, dot]
      by_contra h
      apply he
      exact ⟨i,j,k,hij,left_ne_zero_of_mul h,fun h' => right_ne_zero_of_mul h (by linarith only [h'])⟩
  · push Not at hp
    let z (k : Fin 4) := x k * x 0 + y k * y 0
    have he (i j : Fin 4) : 4 * m i j - 1 = z i * z j := by
      rw [hG]
      dsimp [z]
      linear_combination -(x i * x j + y i * y j) * hu 0 +
        (x j * y 0 - y j * x 0) * hp i 0
    have hz (i : Fin 4) : z i ^ 2 = 1 := by nlinarith only [he i i, hd i]
    exact (balanced_signs_not_extreme hd z hz he hm).elim

end Planar

theorem balanced_extreme_planar {m : Moments (Fin 4)} (hd : ∀ i, m i i = 1/2)
    (hm : m ∈ (D 4).extremePoints ℝ) :
    ∃ x y : Fin 4 → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = 1) ∧
      (∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) ∧ ThreeLines x y := by
  obtain ⟨u,_,hu⟩ := gram_coordinates ((balanced_mem_D_iff hd).mp hm.1)
    (by intro i; simp [hd]; norm_num)
  let v (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (u i)
  have hG (i j : Fin 4) : 4 * m i j - 1 = ⟪v i,v j⟫ := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    exact hu i j
  have hv (i : Fin 4) : ⟪v i,v i⟫ = 1 := by rw [← hG, hd]; norm_num
  obtain ⟨p,q,hpq⟩ := Planar.pair_spans v hm hd hG
  obtain ⟨x,y,hxy⟩ := pair_planar v hv p q hpq
  have he (i j : Fin 4) := (hG i j).trans (hxy i j)
  exact ⟨x,y,fun i => by nlinarith only [he i i,hd i],he,Planar.planar_three_lines hm hd he⟩

/-- A balanced matrix with a planar Gram representation has a size-two model,
regardless of whether the vectors determine three distinct lines. -/
theorem planar_size_two {m : Moments (Fin 4)} {x y : Fin 4 → ℝ}
    (hu : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (hg : ∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) :
    m ∈ fixedSizeMoments (Fin 4) 2 := by
  obtain ⟨P,hp,he⟩ := planar_realization x y hu
  refine ⟨P,hp,?_⟩
  funext i j
  rw [he]
  linarith only [hg i j]

/-- Theorem 1.3(ii). No initial membership assumption on the balanced
matrix is needed. -/
theorem balanced_extreme_iff {m : Moments (Fin 4)} (hd : ∀ i, m i i = 1/2) :
    m ∈ (D 4).extremePoints ℝ ↔
    ∃ x y : Fin 4 → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = 1) ∧
      (∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) ∧ ThreeLines x y := by
  refine ⟨balanced_extreme_planar hd, ?_⟩
  rintro ⟨x,y,hu,hg,hl⟩
  have hm : m ∈ D 4 := matrix_mem_D ⟨2,by decide,planar_size_two hu hg⟩
  unfold D at hm ⊢
  rw [normal_tracial_moment_set_eq] at hm ⊢
  exact planar_extreme hm hd hg hl

/-- The least realizing size in Theorem 1.3(ii). -/
theorem balanced_extreme_least_size {m : Moments (Fin 4)} (hd : ∀ i, m i i = 1/2)
    (hm : m ∈ (D 4).extremePoints ℝ) :
    IsLeast {d : ℕ | 0 < d ∧ m ∈ fixedSizeMoments (Fin 4) d} 2 := by
  obtain ⟨x,y,hu,hg,_⟩ := balanced_extreme_planar hd hm
  refine ⟨⟨by decide, planar_size_two hu hg⟩, ?_⟩
  rintro d ⟨hd₀,hmem⟩
  by_contra h
  have he : d = 1 := by omega
  subst d
  exact half_not_size_one hd hmem

end SynchronousBinary.Tsirelson
