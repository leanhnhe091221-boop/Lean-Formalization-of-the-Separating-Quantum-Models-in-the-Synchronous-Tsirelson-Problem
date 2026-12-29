import SynchronousBinary.Tsirelson.Rational
import SynchronousBinary.FourProjectionApproximation
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Section 18.2. The spectral test (18.1) cannot separate four projections
when the polynomial has degree at most two. The two value sets below allow
arbitrary polynomials. Their low-degree reduction uses actual operator evaluation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations
open scoped ComplexOrder

/-- Evaluate a rational polynomial in a possibly noncommutative complex algebra. -/
def spectralEval {A : Type} [Ring A] [Algebra ℂ A] (p : Polynomial ℚ) (x : A) : A :=
  Polynomial.aeval x (p.map (algebraMap ℚ ℂ))

/-- Formula (18.1), evaluated in faithful normal tracial realizations.
The diagonal coefficients in c are the linear terms bᵢ. -/
def tracialSpectralValues (p : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) : Set ℝ :=
  {y | ∃ (m : Moments (Fin 4)) (r : NormalTracialRealization m),
    (r.trace (spectralEval p (∑ i, r.projections i))).re + rationalScore c m = y}

/-- Formula (18.1) in full matrix algebras with normalized trace. -/
def matrixSpectralValues (p : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) : Set ℝ :=
  {y | ∃ (d : ℕ) (_ : 0 < d) (P : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, IsMatrixProjection (P i)) ∧
    (spectralEval p (∑ i, P i)).trace.re / d + rationalScore c (matrixMoments P) = y}

/-- The first three power traces of the sum depend only on pairwise moments. -/
def quadraticTrace {ι : Type} [Fintype ι] (p : Polynomial ℚ) (m : Moments ι) : ℝ :=
  (p.coeff 0 : ℝ) + (p.coeff 1 : ℝ) * ∑ i, m i i + (p.coeff 2 : ℝ) * ∑ i, ∑ j, m i j

theorem quadraticTrace_eq {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    (p : Polynomial ℚ) (hp : p.natDegree ≤ 2) (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1)
    (P : ι → A) (hP : ∀ i, P i * P i = P i) (m : Moments ι)
    (hm : ∀ i j, m i j = (τ (P i * P j)).re) :
    (τ (spectralEval p (∑ i, P i))).re = quadraticTrace p m := by
  have he : (p.map (algebraMap ℚ ℂ)).natDegree < 3 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hp)
  rw [spectralEval, Polynomial.aeval_eq_sum_range' he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_two,
    Polynomial.coeff_map, Finset.sum_mul_sum, map_add, map_smul, smul_eq_mul, hτ, mul_one,
    map_sum, Complex.add_re, Complex.mul_re, Complex.re_sum, quadraticTrace, hm, hP]
  simp

/-- Four-projection approximation gives equality of infima for every continuous
function of the ten entries, without any finite-dimensional attainment hypothesis. -/
theorem four_continuous_infimum (F : Moments (Fin 4) → ℝ) (hF : Continuous F) :
    sInf (F '' normalTracialMomentSet (Fin 4)) =
      sInf (F '' {m : Moments (Fin 4) | MatrixRealizable m}) := by
  let M : Set (Moments (Fin 4)) := {m | MatrixRealizable m}
  have hsub : M ⊆ normalTracialMomentSet (Fin 4) := by
    intro m hm
    have h : m ∈ finiteNormalTracialMomentSet (Fin 4) := by
      rw [finite_normal_tracial_moment_set_eq]
      exact matrixRealizable_finiteTracial hm
    obtain ⟨r,_⟩ := h
    exact ⟨r⟩
  have hne : M.Nonempty := by
    let P : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 0
    exact ⟨matrixMoments P, 1, by decide, P, fun _ => by simp [P, IsMatrixProjection], rfl⟩
  have hb := (normal_tracial_moments_compact_convex.1.image hF).bddBelow
  have hmb : BddBelow (F '' M) := hb.mono (Set.image_mono hsub)
  apply le_antisymm (csInf_le_csInf hb (hne.image F) (Set.image_mono hsub))
  apply le_csInf ((hne.mono hsub).image F)
  rintro _ ⟨m,⟨r⟩,rfl⟩
  have hclosed : IsClosed {a | sInf (F '' M) ≤ F a} := isClosed_le continuous_const hF
  apply closure_minimal (s := M) _ hclosed
  · apply (matrixApproximable_iff_mem_closure _).mp
    rcases normal_model_cstar_moments r with ⟨A,hA,hO,hS,τ,P,h1,htr,hP,ht,_⟩
    rw [show m = (fun i j => (τ (P i * P j)).re) from funext fun i => funext (ht i)]
    exact four_projection_matrixApproximable τ h1 htr P hP
  · exact fun a ha => csInf_le hmb ⟨a,ha,rfl⟩

theorem quadratic_tracial_values (p : Polynomial ℚ) (hp : p.natDegree ≤ 2)
    (c : UpperEntry (Fin 4) → ℚ) :
    tracialSpectralValues p c =
      (fun m => quadraticTrace p m + rationalScore c m) '' normalTracialMomentSet (Fin 4) := by
  have h (m : Moments (Fin 4)) (r : NormalTracialRealization m) :
      (r.trace (spectralEval p (∑ i, r.projections i))).re = quadraticTrace p m :=
    quadraticTrace_eq p hp r.trace.toLinearMap r.normalized r.projections
      (fun i => (r.isProjection i).isIdempotentElem.eq) m r.moments
  ext y
  constructor
  · rintro ⟨m,r,rfl⟩
    exact ⟨m,⟨r⟩,by rw [h m r]⟩
  · rintro ⟨m,⟨r⟩,rfl⟩
    exact ⟨m,r,by rw [h m r]⟩

theorem quadratic_matrix_values (p : Polynomial ℚ) (hp : p.natDegree ≤ 2)
    (c : UpperEntry (Fin 4) → ℚ) :
    matrixSpectralValues p c =
      (fun m => quadraticTrace p m + rationalScore c m) ''
        {m : Moments (Fin 4) | MatrixRealizable m} := by
  have h (d : ℕ) (hd : 0 < d) (P : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
      (hP : ∀ i, IsMatrixProjection (P i)) :
      (spectralEval p (∑ i, P i)).trace.re / d = quadraticTrace p (matrixMoments P) := by
    let τ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ := (d:ℂ)⁻¹ • Matrix.traceLinearMap (Fin d) ℂ ℂ
    have hτ (X : Matrix (Fin d) (Fin d) ℂ) : τ X = X.trace / (d:ℂ) := by
      simp [τ, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hτ1 : τ 1 = 1 := by rw [hτ]; simp [Nat.ne_of_gt hd]
    rw [← quadraticTrace_eq p hp τ hτ1 P (fun i => (hP i).1) (matrixMoments P)
      (by intro i j; rw [hτ]; simp [matrixMoments]), hτ]
    simp
  ext y
  constructor
  · rintro ⟨d,hd,P,hP,rfl⟩
    exact ⟨matrixMoments P,⟨d,hd,P,hP,rfl⟩,by rw [h d hd P hP]⟩
  · rintro ⟨m,⟨d,hd,P,hP,rfl⟩,rfl⟩
    exact ⟨d,hd,P,hP,by rw [h d hd P hP]⟩

/-- In (18.1), every polynomial of degree at most two has identical infima. -/
theorem quadratic_spectral_infima (p : Polynomial ℚ) (hp : p.natDegree ≤ 2)
    (c : UpperEntry (Fin 4) → ℚ) :
    sInf (tracialSpectralValues p c) = sInf (matrixSpectralValues p c) := by
  rw [quadratic_tracial_values p hp c, quadratic_matrix_values p hp c]
  apply four_continuous_infimum
  apply Continuous.add _ (rationalScore c).continuous
  unfold quadraticTrace
  fun_prop

theorem spectral_gap_degree (p : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ)
    (h : sInf (tracialSpectralValues p c) < sInf (matrixSpectralValues p c)) :
    3 ≤ p.natDegree := by
  by_contra! hl
  exact h.ne (quadratic_spectral_infima p (Nat.le_of_lt_succ hl) c)

end SynchronousBinary.Tsirelson
