import SynchronousBinary.Tsirelson.DualClusters

/-! §16.3. Summation by parts for the four positive jumps of K,
and sharpness of the first variation in matrix coordinates. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

def energy (p : Rank) (κ x : Ix → ℝ) : ℝ := ∑ i, κ (p i) * x i

def jump (κ : Ix → ℝ) (j : Fin 4) : ℝ := κ j.succ - κ j.castSucc

theorem topSum_reindex (p : Rank) (j : Fin 4) (x : Ix → ℝ) :
    topSum p j x = ∑ i : Ix, if i.val ≤ j.val then x (p.symm i) else 0 := by
  rw [← Equiv.sum_comp p (fun i : Ix => if i.val ≤ j.val then x (p.symm i) else 0)]
  simp only [topSum, Equiv.symm_apply_apply]

theorem energy_eq (p : Rank) (κ x : Ix → ℝ) :
    energy p κ x = κ 4 * (∑ i, x i) - ∑ j, jump κ j * topSum p j x := by
  unfold energy
  rw [← Equiv.sum_comp p.symm (fun i => κ (p i) * x i), ← Equiv.sum_comp p.symm x]
  simp_rw [topSum_reindex]
  norm_num [Ix, Fin.sum_univ_succ, jump]
  simp +decide only [↓reduceIte]
  ring!

theorem topSum_inj (p : Rank) (x y : Ix → ℝ) (ht : (∑ i, x i) = ∑ i, y i)
    (hs : ∀ j, topSum p j x = topSum p j y) : x = y := by
  rw [← Equiv.sum_comp p.symm x, ← Equiv.sum_comp p.symm y] at ht
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  norm_num [topSum_reindex, Ix, Fin.sum_univ_succ] at ht h0 h1 h2 h3
  funext i
  obtain ⟨j,rfl⟩ := p.symm.surjective i
  fin_cases j <;> norm_num <;> linarith! only [ht,h0,h1,h2,h3]

theorem energy_order (p : Rank) {κ : Ix → ℝ} (hκ : StrictMono κ) (x y : Ix → ℝ)
    (ht : (∑ i, x i) = ∑ i, y i) (hs : ∀ j, topSum p j x ≤ topSum p j y) :
    energy p κ y ≤ energy p κ x ∧
      (energy p κ x = energy p κ y → ∀ j, topSum p j x = topSum p j y) := by
  have hj (j : Fin 4) : 0 < jump κ j := sub_pos.mpr (hκ Fin.castSucc_lt_succ)
  have hn (j) : 0 ≤ jump κ j * (topSum p j y - topSum p j x) :=
    mul_nonneg (hj j).le (sub_nonneg.mpr (hs j))
  have he : energy p κ x - energy p κ y =
      ∑ j, jump κ j * (topSum p j y - topSum p j x) := by
    rw [energy_eq, energy_eq, ht]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  constructor
  · rw [← sub_nonneg, he]
    exact Finset.sum_nonneg fun i _ => hn i
  · intro h i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
      (he.symm.trans (sub_eq_zero.mpr h)) i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hj i).ne')).symm

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {V : Type*} [CStarAlgebra V]
    (q : V →⋆ₐ[ℂ] Matrix Ix Ix B) (p : Rank)

def upper (j : Fin 4) : Matrix Ix Ix B :=
  Matrix.diagonal fun i => if (p i).val ≤ j.val then 1 else 0

theorem diagonal_of_commute (X : V)
    (Q : Fin 4 → V) (lift : ∀ j, q (Q j) = upper p j)
    (hc : ∀ j : Fin 4, Q j * X = X * Q j) :
    q X = Matrix.diagonal (fun i => q X i i) := by
  have hh (j : Fin 4) (a b : Ix) :
      (if (p a).val ≤ j.val then (1:B) else 0) * q X a b =
        q X a b * (if (p b).val ≤ j.val then 1 else 0) := by
    have h := congrArg q (hc j)
    rw [map_mul, map_mul, lift j] at h
    simpa only [upper, Matrix.diagonal_mul, Matrix.mul_diagonal] using
      congrArg (fun M : Matrix Ix Ix B => M a b) h
  ext a b
  by_cases hab : a = b
  · subst b
    simp
  rw [Matrix.diagonal_apply_ne _ hab]
  rcases lt_or_gt_of_ne (p.injective.ne hab) with h|h
  · let j : Fin 4 := ⟨(p a).val, by
      have ha : (p a).val < (p b).val := h
      have hb : (p b).val < 5 := (p b).isLt
      omega⟩
    have ha : (p a).val ≤ j.val := le_rfl
    have hb : ¬ (p b).val ≤ j.val := not_le.mpr h
    simpa [ha,hb] using hh j a b
  · let j : Fin 4 := ⟨(p b).val, by
      have hb : (p b).val < (p a).val := h
      have ha : (p a).val < 5 := (p a).isLt
      omega⟩
    have ha : ¬ (p a).val ≤ j.val := not_le.mpr h
    have hb : (p b).val ≤ j.val := le_rfl
    simpa [ha,hb] using (hh j a b).symm

variable [PartialOrder V] (θ : V →ₚ[ℂ] ℂ) (σ : B →ₗ[ℂ] ℂ)

def Decomposition : Prop := ∀ Y : V, 5 * (θ Y).re = ∑ i, (σ (q Y i i)).re

theorem upper_trace (Q : Fin 4 → V) (lift : ∀ j, q (Q j) = upper p j)
    (hd : Decomposition q θ σ) (X : V) (j : Fin 4) :
    5 * (θ (Q j * X)).re = topSum p j (fun i => (σ (q X i i)).re) := by
  rw [hd, map_mul, lift j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [upper, Matrix.diagonal_mul]
  split <;> simp

variable [StarOrderedRing V]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ)

/-- The exact first variation inequality. Equality forces diagonality and
the prescribed individual laws on the five corners. -/
theorem first_variation (Q : Fin 4 → V) (lift : ∀ j, q (Q j) = upper p j)
    (hQ : ∀ j, IsStarProjection (Q j)) (hτ : τ 1 = 1) (hθ : θ 1 = 1) (hσ : σ 1 = 1)
    (cyc : ∀ a b, θ (a*b) = θ (b*a)) (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hd : Decomposition q θ σ) {κ : Ix → ℝ} (hκ : StrictMono κ)
    {Z : Ix → A} {X : V} (hz : ∀ i, IsSelfAdjoint (Z i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ (blocks p Z) X) :
    let a := energy p κ (fun i => (τ (blocks p Z i)).re)
    let x := energy p κ (fun i => (σ (q X i i)).re)
    a ≤ x ∧ (x = a → q X = Matrix.diagonal (fun i => q X i i) ∧
      ∀ i (k : ℕ), (σ ((q X i i)^k)).re = (τ (blocks p Z i ^ k)).re) := by
  have ht (j) : 5 * (θ (Q j)).re = upperMoment τ p Z j 0 := by
    simpa only [mul_one, map_one, Matrix.one_apply_eq, upperMoment, topSum, pow_zero, hσ, hτ]
      using upper_trace q p θ σ Q lift hd 1 j
  have hc (j) := cut_order τ θ hτ hθ cyc faith hz hx hm (hQ j) (ht j)
  let x (k : ℕ) (i : Ix) := (σ (q (X^k) i i)).re
  let y (k : ℕ) (i : Ix) := (τ (blocks p Z i ^ k)).re
  have hs (k : ℕ) : (∑ i, x k i) = ∑ i, y k i := (hd _).symm.trans (hm k)
  have hp (j) : topSum p j (x 1) ≤ topSum p j (y 1) := by
    unfold x y
    rw [pow_one, ← upper_trace q p θ σ Q lift hd]
    exact (hc j).1
  have ho := energy_order p hκ _ _ (hs 1) hp
  simp only [x,y,pow_one] at ho
  refine ⟨ho.1, fun he => ?_⟩
  have hs' (j) := (hc j).2 (by
    rw [upper_trace q p θ σ Q lift hd]
    simpa only [upperMoment, pow_one] using ho.2 he j)
  have heq := diagonal_of_commute q p X Q lift fun j => (hs' j).1
  refine ⟨heq, fun i k => ?_⟩
  have hv : x k = y k := by
    apply topSum_inj p _ _ (hs k)
    intro j
    unfold x y
    rw [← upper_trace q p θ σ Q lift hd]
    exact (hs' j).2 k
  have hi := congrFun hv i
  unfold x y at hi
  rw [map_pow, heq, Matrix.diagonal_pow, Matrix.diagonal_apply_eq] at hi
  exact hi

end SynchronousBinary.Tsirelson.Dual.Clusters
