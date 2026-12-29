import SynchronousBinary.Tsirelson.ResponseSelection

/-! §16.3. Five separated spectral clusters. A cut in each
open gap recovers the joint moments of a saturated projection and the
observable, using just continuous functions of that observable. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open TracialPositivePart Response

abbrev Rank := Equiv.Perm Ix

def center (p : Rank) (i : Ix) : ℝ := 2 - (p i).val

theorem center_sum (p : Rank) : ∑ i, center p i = 0 := by
  unfold center
  rw [Equiv.sum_comp p (fun i : Ix => (2 : ℝ) - i.val)]
  norm_num [Ix, Fin.sum_univ_succ]

/-- The top j+1 clusters, in spectral order. -/
def topSum (p : Rank) (j : Fin 4) (x : Ix → ℝ) : ℝ :=
  ∑ i, if (p i).val ≤ j.val then x i else 0

def InGap (j : Fin 4) (u : ℝ) : Prop :=
  1 - (j.val : ℝ) + 1/4 ≤ u ∧ u ≤ 2 - (j.val : ℝ) - 1/4

variable {A V : Type*} [CStarAlgebra A] [CStarAlgebra V]

def width (Z : Ix → A) : ℝ := (4 * (1 + ‖Z‖))⁻¹

theorem width_pos (Z : Ix → A) : 0 < width Z := by
  unfold width
  positivity

def blocks (p : Rank) (Z : Ix → A) := clusterShift (center p) (width Z) Z

theorem blocks_eq (p : Rank) (Z : Ix → A) (i : Ix) :
    blocks p Z i = center p i • (1:A) + width Z • Z i := by
  simp only [blocks, clusterShift, Complex.coe_smul]

theorem blocks_sa (p : Rank) {Z : Ix → A} (hz : ∀ i, IsSelfAdjoint (Z i)) (i : Ix) :
    IsSelfAdjoint (blocks p Z i) := by
  rw [blocks_eq]
  exact ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add
    ((IsSelfAdjoint.all _).smul (hz i))

theorem blocks_sum (p : Rank) {Z : Ix → A} (hs : (∑ i, Z i) = 0) :
    (∑ i, blocks p Z i) = 0 := by
  simp only [blocks_eq, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    center_sum, hs, smul_zero, zero_smul, add_zero]

theorem width_bound (Z : Ix → A) (i : Ix) : ‖width Z • Z i‖ ≤ 1 / 4 := by
  rw [norm_smul, Real.norm_of_nonneg (width_pos Z).le]
  unfold width
  rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * (1 + ‖Z‖))]
  linarith [norm_le_pi_norm Z i]

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder V] [StarOrderedRing V]

theorem blocks_cut (p : Rank) {Z : Ix → A} (hz : ∀ i, IsSelfAdjoint (Z i))
    (i : Ix) {j : Fin 4} {u : ℝ} (hu : InGap j u) :
    (blocks p Z i - u • (1:A))⁺ =
      if (p i).val ≤ j.val then blocks p Z i - u • (1:A) else 0 := by
  have hx : IsSelfAdjoint (width Z • Z i) := (IsSelfAdjoint.all _).smul (hz i)
  have hb := width_bound Z i
  have hs : IsSelfAdjoint (blocks p Z i - u • (1:A)) :=
    (blocks_sa p hz i).sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  split_ifs with h
  · apply (CFC.posPart_eq_self _).mpr
    rw [sub_nonneg, blocks_eq, ← sub_le_iff_le_add', ← sub_smul]
    have hl := hx.neg_algebraMap_norm_le_self
    rw [Algebra.algebraMap_eq_smul_one, ← neg_smul] at hl
    apply le_trans _ hl
    apply smul_le_smul_of_nonneg_right _ (show (0:A) ≤ 1 from zero_le_one)
    unfold center
    linarith [hu.2, show ((p i).val : ℝ) ≤ j.val by exact_mod_cast h]
  · apply (CFC.posPart_eq_zero_iff _ hs).mpr
    rw [sub_nonpos, blocks_eq, ← le_sub_iff_add_le', ← sub_smul]
    have hl := hx.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hl
    apply le_trans hl
    apply smul_le_smul_of_nonneg_right _ (show (0:A) ≤ 1 from zero_le_one)
    have hj : j.val + 1 ≤ (p i).val := by omega
    unfold center
    linarith [hu.1, show (j.val : ℝ) + 1 ≤ (p i).val by exact_mod_cast hj]

variable (τ : A →ₚ[ℂ] ℂ) (θ : V →ₚ[ℂ] ℂ)

/-- Matching all moments of the equal-weight mixture. -/
def Mixture (D : Ix → A) (X : V) : Prop :=
  ∀ k : ℕ, 5 * (θ (X ^ k)).re = ∑ i, (τ (D i ^ k)).re

theorem mixture_cfc (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    {D : Ix → A} {X : V} (hD : ∀ i, IsSelfAdjoint (D i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ D X) (f : ℝ → ℝ) (hf : Continuous f) :
    5 * (θ (cfc f X)).re = ∑ i, (τ (cfc f (D i))).re := by
  have aux (q : Polynomial ℝ) :
      5 * (θ (Polynomial.aeval X q)).re = ∑ i, (τ (Polynomial.aeval (D i) q)).re := by
    simp only [Polynomial.aeval_eq_sum_range, map_sum, Complex.re_sum, real_trace_smul]
    rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, hm, Finset.mul_sum]
  apply sub_eq_zero.mp
  by_contra h
  let e := |5 * (θ (cfc f X)).re - ∑ i, (τ (cfc f (D i))).re| / 11
  have he : 0 < e := div_pos (abs_pos.mpr h) (by norm_num)
  let r := max ‖X‖ ‖D‖
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-r) r f hf.continuousOn e he
  have h₁ := polynomial_bound θ hθ X hx f hf q e fun x hx' =>
    (hq x (real_spectrum_subset X (le_max_left _ _) hx')).le
  have h₂ (i : Ix) := polynomial_bound τ hτ (D i) (hD i) f hf q e fun x hx' =>
    (hq x (real_spectrum_subset (D i) ((norm_le_pi_norm D i).trans (le_max_right _ _)) hx')).le
  have h₃ : |(∑ i, (τ (Polynomial.aeval (D i) q)).re) - ∑ i, (τ (cfc f (D i))).re| ≤ 5*e := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h₂ i).trans ?_)
    simp [Ix]
  rw [← aux] at h₃
  have ht : |5 * (θ (cfc f X)).re - ∑ i, (τ (cfc f (D i))).re| ≤ 10*e := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₃).1, (abs_le.mp h₃).2]
  unfold e at *
  linarith

variable {p : Rank} {Z : Ix → A} {X : V} {j : Fin 4} {u : ℝ}

def upperMoment (p : Rank) (Z : Ix → A) (j : Fin 4) (k : ℕ) : ℝ :=
  topSum p j fun i => (τ (blocks p Z i ^ k)).re

theorem cfc_cut {R : Type*} [CStarAlgebra R] (v : ℝ) (k : ℕ) (Y : R) (hy : IsSelfAdjoint Y) :
      cfc (fun t : ℝ => (t-v)⁺ * t^k) Y = (Y - v • (1:R))⁺ * Y^k := by
    rw [cfc_mul (fun t : ℝ => (t-v)⁺) (fun t : ℝ => t^k) Y,
      cfc_pow (fun t : ℝ => t) _ _ (by fun_prop) hy,
      cfc_id' _ _ hy, Threshold.shifted_positive_eq Y hy]

theorem cut_moments (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (hz : ∀ i, IsSelfAdjoint (Z i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ (blocks p Z) X) (hu : InGap j u) (k : ℕ) :
    5 * (θ ((X - u • (1:V))⁺ * X^k)).re =
      upperMoment τ p Z j (k+1) - u * upperMoment τ p Z j k := by
  let f (t : ℝ) := (t-u)⁺ * t^k
  have hf : Continuous f := by unfold f; fun_prop
  have h := mixture_cfc τ θ hτ hθ (blocks_sa p hz) hx hm f hf
  rw [cfc_cut u k _ hx] at h
  rw [h]
  unfold upperMoment topSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cfc_cut u k _ (blocks_sa p hz i), blocks_cut p hz i hu]
  split <;> simp only [sub_mul, smul_mul_assoc, one_mul, pow_succ', map_sub, Complex.sub_re,
    real_trace_smul, zero_mul, map_zero, Complex.zero_re, mul_zero, sub_zero]

def cutLevel (j : Fin 4) : ℝ := 3/2 - (j.val : ℝ)

theorem level_mem (j : Fin 4) : InGap j (cutLevel j) := by
  unfold cutLevel InGap
  constructor <;> linarith

/-- Multiplying the equality at the cut by successive powers yields a
triangular recurrence for all joint moments, starting with the prescribed
trace of the projection. -/
theorem cut_order (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (cyc : ∀ a b, θ (a*b) = θ (b*a)) (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hz : ∀ i, IsSelfAdjoint (Z i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ (blocks p Z) X) {Q : V} (hq : IsStarProjection Q)
    (ht : 5 * (θ Q).re = upperMoment τ p Z j 0) :
    5 * (θ (Q*X)).re ≤ upperMoment τ p Z j 1 ∧
    (5 * (θ (Q*X)).re = upperMoment τ p Z j 1 →
      Q * X = X * Q ∧ ∀ k : ℕ, 5 * (θ (Q * X^k)).re = upperMoment τ p Z j k) := by
  let v := cutLevel j
  have hy : IsSelfAdjoint (X - v • (1:V)) :=
    hx.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have hcut (k : ℕ) := cut_moments τ θ hτ hθ hz hx hm (level_mem j) k
  have base : 5 * (θ (X - v • (1:V))⁺).re =
      upperMoment τ p Z j 1 - v * upperMoment τ p Z j 0 := by
    simpa only [pow_zero, mul_one] using hcut 0
  rw [← ht] at base
  have hqv := pairing_shift θ X Q v
  constructor
  · have hle := projection_pairing_le_posPart θ cyc Q _ hq hy
    linarith only [base, ht, hle, hqv]
  intro he
  have hs := cut_saturation θ cyc faith Q _ hq hy (by linarith only [base, ht, hqv, he])
  constructor
  · have hc := congrArg star hs
    rw [star_mul, hy.star_eq, hq.isSelfAdjoint.star_eq,
      (CFC.posPart_nonneg _).isSelfAdjoint.star_eq, ← hs,
      sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hc
    exact (sub_left_inj.mp hc).symm
  · intro k
    induction k with
    | zero => simpa only [pow_zero, mul_one] using ht
    | succ k ih =>
      have ha : 5 * (θ ((X - v • (1:V))⁺ * X^k)).re =
          upperMoment τ p Z j (k+1) - v * upperMoment τ p Z j k := hcut k
      rw [← hs, mul_assoc, sub_mul, smul_mul_assoc, one_mul, ← pow_succ',
        mul_sub, mul_smul_comm, map_sub, Complex.sub_re, real_trace_smul] at ha
      rw [← ih] at ha
      linarith only [ha]

end SynchronousBinary.Tsirelson.Dual.Clusters
