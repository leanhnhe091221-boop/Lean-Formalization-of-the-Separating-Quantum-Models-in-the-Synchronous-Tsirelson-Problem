import SynchronousBinary.Four.Exact.Gram

/-!
# Four Clifford generators in dimension four

In the ordered tensor basis (00, 01, 10, 11), the following matrices are
X ⊗ 1, Y ⊗ 1, Z ⊗ X and Z ⊗ Y for the usual Pauli matrices.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Matrix Complex
open scoped ComplexConjugate

def gamma : Fin 4 → Mat 4 :=
  ![!![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0],
    !![0,0,-I,0; 0,0,0,-I; I,0,0,0; 0,I,0,0],
    !![0,1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,-1,0],
    !![0,-I,0,0; I,0,0,0; 0,0,0,I; 0,0,-I,0]]

lemma gamma_trace (k : Fin 4) : (gamma k).trace = 0 := by
  fin_cases k <;> simp [gamma, Matrix.trace, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
lemma gamma_star (k : Fin 4) : star (gamma k) = gamma k := by
  apply Matrix.ext
  intro i j
  rw [star_eq_conjTranspose, conjTranspose_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [gamma]

private def gammaAction (x : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![x 2, x 3, x 0, x 1],
    ![-I*x 2, -I*x 3, I*x 0, I*x 1],
    ![x 1, x 0, -x 3, -x 2],
    ![-I*x 1, I*x 0, I*x 3, -I*x 2]]

private lemma gamma_mulVec (k : Fin 4) (x : Fin 4 → ℂ) :
    gamma k *ᵥ x = gammaAction x k := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [gamma, gammaAction, mulVec, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 1200000 in
lemma gamma_clifford (k l : Fin 4) :
    gamma k * gamma l + gamma l * gamma k = if k = l then (1 : Mat 4) + 1 else 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [gamma_mulVec]
  funext i
  fin_cases k <;> fin_cases l <;> fin_cases i <;>
    simp [gammaAction, Matrix.add_mulVec, ← mul_assoc, Complex.I_mul_I]

def spin (x : Vec) : Mat 4 := ∑ k, x k • gamma k

lemma spin_star (x : Vec) : star (spin x) = spin x := by
  simp only [spin, star_sum, star_smul, star_trivial, gamma_star]

lemma spin_trace (x : Vec) : (spin x).trace = 0 := by
  simp [spin, Matrix.trace_sum, Matrix.trace_smul, gamma_trace]

lemma spin_clifford (x y : Vec) :
    spin x * spin y + spin y * spin x = (∑ k, x k * y k) • ((1 : Mat 4) + 1) := by
  have h₁ (x y : Vec) : spin x * spin y =
      ∑ k, ∑ l, (x k * y l) • (gamma k * gamma l) := by
    unfold spin
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (y _) (x _)]
  have h₂ : spin y * spin x =
      ∑ k, ∑ l, (x k * y l) • (gamma l * gamma k) := by
    rw [h₁, Finset.sum_comm]
    simp only [mul_comm (y _) (x _)]
  rw [h₁ x y, h₂, ← Finset.sum_add_distrib, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Finset.sum_add_distrib, ← smul_add, gamma_clifford, smul_ite, smul_zero]
  simp

lemma spin_sq {x : Vec} (hx : ∑ k, (x k)^2 = 1) : spin x * spin x = 1 := by
  have h := spin_clifford x x
  simp only [← sq, hx, one_smul] at h
  rw [sq] at h
  apply (smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp
  rwa [two_smul, two_smul]

lemma spin_trace_mul (x y : Vec) : (spin x * spin y).trace.re = 4 * ∑ k, x k * y k := by
  have h := congrArg (fun A : Mat 4 => A.trace.re) (spin_clifford x y)
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_mul_comm (spin y) (spin x), Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re] at h
  norm_num at h
  linarith

def spinProjection (x : Vec) : Mat 4 := (1 / 2 : ℝ) • (1 + spin x)

lemma spinProjection_isProjection {x : Vec} (hx : ∑ k, (x k)^2 = 1) :
    IsStarProjection (spinProjection x) := by
  have he : (1 + spin x) * (1 + spin x) = (2 : ℝ) • (1 + spin x) := by
    rw [add_mul, one_mul, mul_add, mul_one, spin_sq hx, two_smul, add_comm (spin x) 1]
  rw [isStarProjection_iff']
  constructor
  · unfold spinProjection
    rw [smul_mul_assoc, mul_smul_comm, he, smul_smul, smul_smul]
    norm_num
  · simp [spinProjection, star_smul, spin_star]

lemma spinProjection_moments (x y : Vec) :
    (spinProjection x * spinProjection y).trace.re / 4 =
      (1 + ∑ k, x k * y k) / 4 := by
  unfold spinProjection
  rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one]
  simp only [Matrix.trace_smul, Matrix.trace_add, spin_trace, Matrix.trace_one, Fintype.card_fin,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.natCast_re, spin_trace_mul, Complex.zero_re]
  ring

/-- The central case of Proposition 4.4, for all moments on the slice. -/
theorem half_realized {m : Moment} (hm : MatrixApproximable m) (hh : ∀ i, m i i = 1 / 2) :
    RealizedAt 4 m := by
  obtain ⟨v,hv,hg⟩ := half_gram_vectors hm hh
  refine ⟨fun i => spinProjection (v i), fun i => spinProjection_isProjection (hv i), ?_⟩
  funext i j
  rw [matrixMoments, Nat.cast_ofNat, spinProjection_moments, hg i j]
  ring

end SynchronousBinary.FourExact
