import SynchronousBinary.Tsirelson.DualQuantile
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! §16.2. Monotone coupling for a finitely supported law and a bounded
law. The coupled pairing can be larger than the original one. This is the
direction needed for the inverse quadratic inequality, and avoids having to
enlarge a diffuse target by an auxiliary random variable. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual
open scoped ComplexOrder CStarAlgebra
open Filter TracialPositivePart VonNeumannOrder VonNeumannProjection

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
variable {n : ℕ}

omit [StarOrderedRing A] in
theorem real_trace_smul (r : ℝ) (X : A) : (τ (r • X)).re = r * (τ X).re := by
  rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem polynomial_bound (hτ : τ 1 = 1) (X : A) (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : Continuous f) (p : Polynomial ℝ) (ε : ℝ)
    (hp : ∀ x ∈ spectrum ℝ X, |p.eval x - f x| ≤ ε) :
    |(τ (Polynomial.aeval X p)).re - (τ (cfc f X)).re| ≤ ε := by
  have hc : Continuous p.eval := p.continuous
  have lo : cfc f X ≤ cfc (fun x => p.eval x + ε) X := by
    apply cfc_mono _ hf.continuousOn (by fun_prop)
    intro x hx
    linarith [(abs_le.mp (hp x hx)).1]
  have hi : cfc p.eval X ≤ cfc (fun x => f x + ε) X := by
    apply cfc_mono _ hc.continuousOn (by fun_prop)
    intro x hx
    linarith [(abs_le.mp (hp x hx)).2]
  rw [cfc_add X p.eval (fun _ => ε) hc.continuousOn, cfc_const ε X hX, cfc_polynomial p X hX,
    Algebra.algebraMap_eq_smul_one] at lo
  rw [cfc_add X f (fun _ => ε) hf.continuousOn, cfc_const ε X hX, cfc_polynomial p X hX,
    Algebra.algebraMap_eq_smul_one] at hi
  have hl : (τ (cfc f X)).re ≤ (τ (Polynomial.aeval X p + ε • (1:A))).re :=
    (Complex.le_def.mp (τ.monotone lo)).1
  have hu : (τ (Polynomial.aeval X p)).re ≤ (τ (cfc f X + ε • (1:A))).re :=
    (Complex.le_def.mp (τ.monotone hi)).1
  rw [map_add, Complex.add_re, real_trace_smul, hτ, Complex.one_re, mul_one] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [PartialOrder A] [StarOrderedRing A] in
theorem real_spectrum_subset (X : A) {r : ℝ} (h : ‖X‖ ≤ r) :
    spectrum ℝ X ⊆ Set.Icc (-r) r := by
  intro x hx
  obtain (hs|hn) := subsingleton_or_nontrivial A
  · exfalso
    apply hx
    change IsUnit (algebraMap ℝ A x - X)
    rw [Subsingleton.elim (algebraMap ℝ A x - X) (1 : A)]
    exact isUnit_one
  · exact abs_le.mp (by simpa using (spectrum.norm_le_norm_of_mem hx).trans h)

theorem moments_cfc (hτ : τ 1 = 1) (hσ : σ 1 = 1)
    (X : A) (Y : B) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hm : ∀ k : ℕ, (τ (X ^ k)).re = (σ (Y ^ k)).re) (f : ℝ → ℝ) (hf : Continuous f) :
    (τ (cfc f X)).re = (σ (cfc f Y)).re := by
  have aux (p : Polynomial ℝ) :
      (τ (Polynomial.aeval X p)).re = (σ (Polynomial.aeval Y p)).re := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    simp only [map_sum, Complex.re_sum, real_trace_smul, hm]
  apply sub_eq_zero.mp
  by_contra h
  let e := |(τ (cfc f X)).re - (σ (cfc f Y)).re| / 3
  have he : 0 < e := div_pos (abs_pos.mpr h) (by norm_num)
  let r := max ‖X‖ ‖Y‖
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-r) r f hf.continuousOn e he
  have h1 := polynomial_bound τ hτ X hX f hf p e fun x hx =>
    (hp x (real_spectrum_subset X (le_max_left _ _) hx)).le
  have h2 := polynomial_bound σ hσ Y hY f hf p e fun x hx =>
    (hp x (real_spectrum_subset Y (le_max_right _ _) hx)).le
  rw [aux] at h1
  have hab := abs_sub_le (τ (cfc f X)).re (σ (Polynomial.aeval Y p)).re (σ (cfc f Y)).re
  rw [abs_sub_comm (τ (cfc f X)).re (σ (Polynomial.aeval Y p)).re] at hab
  unfold e at *
  linarith

/-- A finite spectral law represented by a base point and nonnegative
increments times the nested upper level projections. -/
def staircase (b : ℝ) (w : Fin n → ℝ) (P : Fin n → A) : A :=
  b • (1 : A) + ∑ i, w i • P i

def FiniteSteps (X : A) : Prop :=
  ∃ (n : ℕ) (b : ℝ) (w : Fin n → ℝ) (P : Fin n → A),
    (∀ i, 0 ≤ w i) ∧ (∀ i, IsStarProjection (P i)) ∧ Antitone P ∧ X = staircase b w P

omit [PartialOrder A] [StarOrderedRing A] in
theorem staircase_sa (b : ℝ) (w : Fin n → ℝ) (P : Fin n → A)
    (hP : ∀ i, IsStarProjection (P i)) : IsSelfAdjoint (staircase b w P) := by
  unfold IsSelfAdjoint staircase
  simp only [star_add, star_smul, star_trivial, star_one, star_sum]
  simp only [(hP _).isSelfAdjoint.star_eq]

theorem flag_mul (P : Fin n → A) (hP : ∀ i, IsStarProjection (P i))
    (ha : Antitone P) (i j : Fin n) : P i * P j = P (max i j) := by
  rcases le_total i j with h|h
  · rw [max_eq_right h]
    exact ((hP j).le_iff_mul_eq_right (hP i)).mp (ha h)
  · rw [max_eq_left h]
    exact ((hP i).le_iff_mul_eq_left (hP j)).mp (ha h)

omit [StarOrderedRing A] in
theorem staircase_trace (b : ℝ) (w : Fin n → ℝ) (P : Fin n → A) (Z : A) :
    (τ (staircase b w P * Z)).re = b * (τ Z).re + ∑ i, w i * (τ (P i * Z)).re := by
  simp only [staircase, add_mul, smul_mul_assoc, one_mul, Finset.sum_mul, map_add, map_sum,
    Complex.add_re, Complex.re_sum, real_trace_smul]

theorem staircase_step (b : ℝ) (w : Fin n → ℝ) (P : Fin n → A)
    (hP : ∀ i, IsStarProjection (P i)) (ha : Antitone P) (i : Fin n) (Z : A) :
    (τ (P i * (staircase b w P * Z))).re =
      b * (τ (P i * Z)).re + ∑ j, w j * (τ (P (max i j) * Z)).re := by
  simp only [staircase, ← mul_assoc, mul_add, mul_smul_comm, mul_one, Finset.mul_sum,
    flag_mul P hP ha, add_mul, smul_mul_assoc, Finset.sum_mul, map_add,
    map_sum, Complex.add_re, Complex.re_sum, real_trace_smul]

theorem staircase_moments (hτ : τ 1 = 1) (hσ : σ 1 = 1) (b : ℝ) (w : Fin n → ℝ)
    (P : Fin n → A) (Q : Fin n → B)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (ha : Antitone P) (hb : Antitone Q) (hm : ∀ i, (τ (P i)).re = (σ (Q i)).re)
    (k : ℕ) : (τ ((staircase b w P)^k)).re = (σ ((staircase b w Q)^k)).re := by
  have he (k : ℕ) (i : Fin n) :
      (τ (P i * (staircase b w P)^k)).re = (σ (Q i * (staircase b w Q)^k)).re := by
    induction k generalizing i with
    | zero => simpa using hm i
    | succ k ih =>
      rw [pow_succ', pow_succ', staircase_step τ b w P hP ha, staircase_step σ b w Q hQ hb]
      simp_rw [ih]
  induction k with
  | zero => simp [hτ, hσ]
  | succ k ih =>
    rw [pow_succ', pow_succ', staircase_trace, staircase_trace, ih]
    simp_rw [he]

omit [StarOrderedRing A] in
theorem pairing_shift (X P : A) (t : ℝ) :
    (τ (P * (X - t • (1 : A)))).re = (τ (P * X)).re - t * (τ P).re := by
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, Complex.sub_re, real_trace_smul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

theorem compare_upper (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x)) (hθ : θ 1 = 1)
    (X P : A) (Y Q : N.toStarSubalgebra)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hm : ∀ k : ℕ, (τ (X ^ k)).re = (θ (Y ^ k)).re)
    (hp : IsStarProjection P) (hq : Upper N Y Q)
    (he : (τ P).re = (θ Q).re) :
    (τ (P * X)).re ≤ (θ (Q * Y)).re := by
  obtain ⟨t, hit⟩ := upper_cut N Y Q hY hq
  have law : (τ (X - t • (1 : A))⁺).re = (θ (Y - t • (1 : N.toStarSubalgebra))⁺).re := by
    rw [Threshold.shifted_positive_eq X hX, Threshold.shifted_positive_eq Y hY]
    exact moments_cfc τ θ hτ hθ X Y hX hY hm _ (by fun_prop)
  have h := projection_pairing_le_posPart τ ht P (X - t • (1 : A)) hp
    (hX.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))
  rw [law, ← hit, pairing_shift, pairing_shift, he] at h
  exact (sub_le_sub_iff_right _).mp h

/-- One-coordinate comparison of an arbitrary pair. X and Y have the same
law, and R has finitely many spectral steps. The copy of R in the diffuse
algebra has its exact power moments and no smaller pairing with Y. -/
theorem monotone_coupling (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (hθ : θ 1 = 1) (hn : NormalOnProjections N θ) (hd : Diffuse N)
    (X R : A) (Y : N.toStarSubalgebra)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hm : ∀ k : ℕ, (τ (X ^ k)).re = (θ (Y ^ k)).re) (hs : FiniteSteps R) :
    ∃ S : N.toStarSubalgebra, IsSelfAdjoint S ∧
      (∀ k : ℕ, (τ (R ^ k)).re = (θ (S ^ k)).re) ∧
      (τ (R * X)).re ≤ (θ (S * Y)).re := by
  obtain ⟨n, b, w, P, hw, hp, ha, rfl⟩ := hs
  let a (i : Fin n) := (τ (P i)).re
  have ha' : Antitone a := fun _ _ h => (Complex.le_def.mp (τ.monotone (ha h))).1
  have h0 (i : Fin n) : 0 ≤ a i := (Complex.nonneg_iff.mp (τ.map_nonneg (hp i).nonneg)).1
  have h1 (i : Fin n) : a i ≤ (θ 1).re := by
    rw [hθ, ← hτ]
    exact (Complex.le_def.mp (τ.monotone (hp i).le_one)).1
  obtain ⟨Q, hq, hb, he⟩ := upper_flag N θ hn hd Y hY a ha' h0 h1
  refine ⟨staircase b w Q, staircase_sa _ _ _ (fun i => (hq i).1),
    staircase_moments τ θ hτ hθ b w P Q hp (fun i => (hq i).1) ha hb (fun i => (he i).symm), ?_⟩
  have hf := hm 1
  simp only [pow_one] at hf
  rw [staircase_trace, staircase_trace, hf]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (compare_upper τ N θ hτ ht hθ X (P i) Y (Q i) hX hY hm (hp i) (hq i) (he i).symm) (hw i))

end SynchronousBinary.Tsirelson.Dual
