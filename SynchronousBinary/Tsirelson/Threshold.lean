import SynchronousBinary.VonNeumannPositivePartTrace

/-! §11. Elimination of all auxiliary variables in (11.3) at once.
The projections attaining the minimum are actual von Neumann algebra
elements. Zero-based indices in Lean correspond to k = 1,...,n. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder OperatorSupport TracialPositivePart

variable {n : ℕ}

/-- The linear coefficient in (11.3) with ℓ = a (1+L) and c = t_h - 2t_p. -/
def linear (a b L c : ℝ) (k : Fin n) : ℝ :=
  b + a * (1 + L) * (k.val + 1 : ℝ) + c * ((k.val + 1 : ℝ) * k.val / 2)

/-- The quadratic grid from Proposition 11.2. -/
def grid (a b L c : ℝ) (k : Fin n) : ℝ :=
  1 + b / a + L * (k.val + 1 : ℝ) + c / a * ((k.val + 1 : ℝ) * k.val / 2)

theorem grid_identity {a : ℝ} (ha : 0 < a) (b L c : ℝ) (k : Fin n) :
    linear a b L c k - a * k.val = a * grid a b L c k := by
  unfold grid linear
  field_simp
  ring

section CStar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
theorem shifted_positive_eq (S : A) (hs : IsSelfAdjoint S) (y : ℝ) :
    (S - y • (1 : A))⁺ = cfc (fun t : ℝ => (t-y)⁺) S := by
  have he : cfc (fun t : ℝ => t-y) S = S - y • (1 : A) := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => y) S, cfc_id' ℝ S hs,
        cfc_const y S hs, Algebra.algebraMap_eq_smul_one]
  rw [CFC.posPart_def, cfcₙ_eq_cfc, ← he, ← cfc_comp (·⁺ : ℝ → ℝ) _ S hs]
  rfl

theorem shifted_positive_antitone (S : A) (hs : IsSelfAdjoint S) :
    Antitone (fun y : ℝ => (S - y • (1 : A))⁺) := by
  intro x y h
  dsimp only
  rw [shifted_positive_eq S hs y, shifted_positive_eq S hs x]
  apply cfc_mono _ (by fun_prop) (by fun_prop)
  intro t _
  exact posPart_mono (sub_le_sub_left h t)

variable (τ : A →ₚ[ℂ] ℂ)

/-- Pair interaction with t_p = -a, written with the earlier indices inside each summand. -/
def auxiliary (S : A) (a : ℝ) (f : Fin n → ℝ) (Q : Fin n → A) : ℝ :=
  ∑ k, (f k * (τ (Q k)).re - a * (τ (Q k * S)).re -
    a * ∑ j ∈ Finset.Iio k, (τ (Q j * Q k)).re)

/-- Spectral contribution in (11.2). -/
def penalty (S : A) (a : ℝ) (y : Fin n → ℝ) : ℝ :=
  -a * ∑ k, (τ (S - y k • (1 : A))⁺).re

omit [StarOrderedRing A] in
private theorem pairing_shift (S Q : A) (y : ℝ) :
    (τ (Q * (S - y • (1 : A)))).re = (τ (Q * S)).re - y * (τ Q).re := by
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, Complex.sub_re, ← Complex.coe_smul,
      map_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem penalty_le_auxiliary (htr : ∀ x z, τ (x*z) = τ (z*x))
    (S : A) (hs : IsSelfAdjoint S) {a : ℝ} (ha : 0 ≤ a) (f y : Fin n → ℝ)
    (hf : ∀ k, f k - a * k.val = a * y k)
    (Q : Fin n → A) (hQ : ∀ k, IsStarProjection (Q k)) :
    penalty τ S a y ≤ auxiliary τ S a f Q := by
  unfold penalty auxiliary
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hp := projection_pairing_le_posPart τ htr (Q k) (S - y k • (1 : A)) (hQ k)
    (hs.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one A)))
  rw [pairing_shift] at hp
  have hpair : (∑ j ∈ Finset.Iio k, (τ (Q j * Q k)).re) ≤ (k.val : ℝ) * (τ (Q k)).re := by
    apply le_trans (Finset.sum_le_sum (s := Finset.Iio k) (fun j _ =>
      projection_pairing_le τ htr (Q j) (Q k) (hQ j) (hQ k).nonneg))
    simp [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hpair ha, mul_le_mul_of_nonneg_left hp ha,
    congrArg (· * (τ (Q k)).re) (hf k)]

omit [StarOrderedRing A] in
theorem auxiliary_eq_penalty_of_nested (S : A) (a : ℝ) (f y : Fin n → ℝ)
    (hf : ∀ k, f k - a * k.val = a * y k)
    (Q : Fin n → A) (nested : ∀ j k, j < k → Q j * Q k = Q k)
    (cut : ∀ k, Q k * (S - y k • (1 : A)) = (S - y k • (1 : A))⁺) :
    auxiliary τ S a f Q = penalty τ S a y := by
  unfold penalty auxiliary
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (∑ j ∈ Finset.Iio k, (τ (Q j * Q k)).re) = (k.val : ℝ) * (τ (Q k)).re := by
    calc
      _ = ∑ _j ∈ Finset.Iio k, (τ (Q k)).re := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [nested j k (Finset.mem_Iio.mp hj)]
      _ = _ := by simp [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [he, ← cut k, pairing_shift]
  linear_combination (τ (Q k)).re * hf k

end CStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Simultaneously optimize the n cuts and arrange the exact multiplication
relations. This holds for repeated thresholds as well. -/
theorem nested_cuts (M : VonNeumannAlgebra H) (S : M.toStarSubalgebra)
    (hs : IsSelfAdjoint S) (y : Fin n → ℝ) (hy : Monotone y) :
    ∃ Q : Fin n → M.toStarSubalgebra, (∀ k, IsStarProjection (Q k)) ∧
      (∀ j k, j < k → Q j * Q k = Q k) ∧
      (∀ k, Q k * (S - y k • (1 : M.toStarSubalgebra)) = (S - y k • (1 : M.toStarSubalgebra))⁺) := by
  let D := fun k => S - y k • (1 : M.toStarSubalgebra)
  refine ⟨fun k => support M (D k)⁺, fun k => support_isProjection M _, ?_, ?_⟩
  · intro j k hjk
    apply ((support_isProjection M _).le_iff_mul_eq_right (support_isProjection M _)).mp
    exact leftSupport_mono (((D k)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) (((D j)⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      (CFC.posPart_nonneg (D k)) (shifted_positive_antitone S hs (hy hjk.le))
  · exact fun k => positive_support_mul M _ (hs.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))

theorem multiple_threshold_minimum (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ x z, τ (x*z) = τ (z*x))
    (S : M.toStarSubalgebra) (hs : IsSelfAdjoint S) {a : ℝ} (ha : 0 ≤ a)
    (f y : Fin n → ℝ) (hf : ∀ k, f k - a * k.val = a * y k) (hy : Monotone y) :
    IsLeast {z | ∃ Q : Fin n → M.toStarSubalgebra, (∀ k, IsStarProjection (Q k)) ∧
      auxiliary τ S a f Q = z} (penalty τ S a y) := by
  obtain ⟨Q, hQ, hnest, hcut⟩ := nested_cuts M S hs y hy
  refine ⟨⟨Q, hQ, auxiliary_eq_penalty_of_nested τ S a f y hf Q hnest hcut⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact penalty_le_auxiliary τ htr S hs ha f y hf R hR

end SynchronousBinary.Tsirelson.Threshold

namespace SynchronousBinary.Tsirelson.Threshold
open scoped ComplexOrder CStarAlgebra
open TracialPositivePart
variable {n : ℕ}

section Score
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- The contribution of the four original variables in Proposition 11.2. -/
def baseScore (τ : A →ₚ[ℂ] ℂ) (C : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ)
    (P : Fin 4 → A) : ℝ :=
  (∑ j, ∑ i ∈ Finset.Iio j, C i j * (τ (P i * P j)).re) + ∑ i, b i * (τ (P i)).re

def thresholdScore (τ : A →ₚ[ℂ] ℂ) (C : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ)
    (a : ℝ) (y : Fin n → ℝ) (P : Fin 4 → A) : ℝ :=
  baseScore τ C b P + penalty τ (∑ i, P i) a y

def interactionScore (τ : A →ₚ[ℂ] ℂ) (C : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ)
    (a : ℝ) (f : Fin n → ℝ) (P : Fin 4 → A) (Q : Fin n → A) : ℝ :=
  baseScore τ C b P + auxiliary τ (∑ i, P i) a f Q

omit [PartialOrder A] in
private theorem projection_sum_sa (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    IsSelfAdjoint (∑ i, P i) := by
  unfold IsSelfAdjoint
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => (hP i).isSelfAdjoint.star_eq
end Score

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The last transfer step of Proposition 11.2, valid for any comparison family of
tracial C*-algebras. The input is transfer of the unrestricted quadratic interactions
(11.3), including the four-variable term. No approximation of the cut projections
is needed in the target. -/
theorem transfer_from_interaction
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ x z, τ (x*z) = τ (z*x))
    {J : Type*} (A : J → Type*) [∀ j, CStarAlgebra (A j)] [∀ j, PartialOrder (A j)]
    [∀ j, StarOrderedRing (A j)]
    (ρ : ∀ j, A j →ₚ[ℂ] ℂ) (hρ : ∀ j x z, ρ j (x*z) = ρ j (z*x))
    (C : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ) {a : ℝ} (ha : 0 < a) (L c : ℝ)
    (hy : Monotone (grid (n := n) a (b 0) L c))
    (P : Fin 4 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (transfer : ∀ Q : Fin n → M.toStarSubalgebra, (∀ k, IsStarProjection (Q k)) →
      ∃ (j : J) (P' : Fin 4 → A j) (Q' : Fin n → A j),
        (∀ i, IsStarProjection (P' i)) ∧ (∀ k, IsStarProjection (Q' k)) ∧
        interactionScore (ρ j) C b a (linear a (b 0) L c) P' Q' ≤
          interactionScore τ C b a (linear a (b 0) L c) P Q) :
    ∃ (j : J) (P' : Fin 4 → A j), (∀ i, IsStarProjection (P' i)) ∧
      thresholdScore (ρ j) C b a (grid (n := n) a (b 0) L c) P' ≤
        thresholdScore τ C b a (grid (n := n) a (b 0) L c) P := by
  obtain ⟨Q, hQ, hmin⟩ := (multiple_threshold_minimum M τ htr _ (projection_sum_sa P hP)
    ha.le _ _ (grid_identity ha (b 0) L c) hy).1
  obtain ⟨j, P', Q', hp, hq, hu⟩ := transfer Q hQ
  refine ⟨j, P', hp, ?_⟩
  unfold thresholdScore
  unfold interactionScore at hu
  rw [hmin] at hu
  exact (add_le_add_right (penalty_le_auxiliary (ρ j) (hρ j) _ (projection_sum_sa P' hp)
    ha.le _ _ (grid_identity ha (b 0) L c) Q' hq) _).trans hu

end SynchronousBinary.Tsirelson.Threshold
