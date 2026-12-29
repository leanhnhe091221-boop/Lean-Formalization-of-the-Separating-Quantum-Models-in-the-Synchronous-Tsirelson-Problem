import SynchronousBinary.Tsirelson.DualOrder

/-! §16.3. Undo the common affine rescaling on the ordered face.
The target corners may be algebraic matrix ultraproducts. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

variable {R B : Type*} [Ring R] [Ring B] [Algebra ℂ R] [Algebra ℂ B]

def affine (a b : ℝ) (x : R) := (a:ℂ) • (1:R) + (b:ℂ) • x

theorem affine_step (τ : R →ₗ[ℂ] ℂ) (a b : ℝ) (x : R) (n k : ℕ) :
    (τ (affine a b x ^ (n+1) * x^k)).re =
      a * (τ (affine a b x ^ n * x^k)).re + b * (τ (affine a b x ^ n * x^(k+1))).re := by
  rw [pow_succ, mul_assoc, pow_succ' x]
  simp only [affine, add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

theorem affine_law (τ : R →ₗ[ℂ] ℂ) (σ : B →ₗ[ℂ] ℂ) (a b : ℝ) {x : R} {y : B}
    (h : ∀ k : ℕ, (τ (x^k)).re = (σ (y^k)).re) (n : ℕ) :
    (τ (affine a b x ^ n)).re = (σ (affine a b y ^ n)).re := by
  suffices ∀ k : ℕ, (τ (affine a b x ^ n * x^k)).re = (σ (affine a b y ^ n * y^k)).re by
    simpa only [pow_zero,mul_one] using this 0
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    intro k
    rw [affine_step, affine_step, ih, ih]

def unshift (c δ : ℝ) (x : B) := affine (-(δ⁻¹ * c)) δ⁻¹ x

theorem shift_unshift (c δ : ℝ) (hδ : 0 < δ) (x : B) :
    affine c δ (unshift c δ x) = x := by
  simp only [unshift, affine, smul_add, smul_smul, ← Complex.ofReal_mul, mul_neg,
    ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, Complex.ofReal_one, one_smul]
  simp only [Complex.ofReal_neg, neg_smul]
  abel

theorem unshift_shift (c δ : ℝ) (hδ : 0 < δ) (x : B) :
    unshift c δ (affine c δ x) = x := by
  simp only [unshift, affine, smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne',
    Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul]
  abel

theorem unshift_sum (p : Rank) (δ : ℝ) {D : Ix → B} (h : (∑ i, D i) = 0) :
    (∑ i, unshift (center p i) δ (D i)) = 0 := by
  simp only [unshift, affine, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, center_sum, h,
    mul_zero, neg_zero, Complex.ofReal_zero, zero_smul, smul_zero, add_zero]

variable {A V : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    (τ : A →ₚ[ℂ] ℂ) (θ : V →ₚ[ℂ] ℂ)
    (p : Rank) (κ : Ix → ℝ) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (q : V →⋆ₐ[ℂ] Matrix Ix Ix (Limit d))

open MatrixAnalysis

abbrev targetTrace := matrixUltratraceLinear d hd (hyperfilter ℕ)

/-- On the minimizing face the recovered corner observables have zero sum
and exactly the individual laws of the original witness. -/
theorem decode (Q : Fin 4 → V) (lift : ∀ j, q (Q j) = upper p j)
    (hQ : ∀ j, IsStarProjection (Q j)) (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (cyc : ∀ a b, θ (a*b) = θ (b*a)) (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hdec : Decomposition q θ (targetTrace d hd)) (hκ : StrictMono κ)
    {Z : Ix → A} {X : V} (hz : ∀ i, IsSelfAdjoint (Z i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ (blocks p Z) X) (hs : (∑ i, q X i i) = 0) :
    let a := energy p κ (fun i => (τ (blocks p Z i)).re)
    let x := energy p κ (fun i => (targetTrace d hd (q X i i)).re)
    a ≤ x ∧ (x = a → ∃ W : Ix → Limit d, Matches τ Z d hd W ∧ (∑ i, W i) = 0 ∧
      q X = Matrix.diagonal (clusterShift (center p) (width Z) W)) := by
  have hσ : targetTrace d hd 1 = 1 := matrixUltratrace_one d hd (hyperfilter ℕ)
  have h := first_variation q p θ _ τ Q lift hQ hτ hθ hσ cyc faith hdec hκ hz hx hm
  refine ⟨h.1, fun he => ?_⟩
  obtain ⟨hdiag,hlaw⟩ := h.2 he
  let D (i : Ix) := q X i i
  let W (i : Ix) := unshift (center p i) (width Z) (D i)
  refine ⟨W, ⟨?_, ?_⟩, unshift_sum p (width Z) hs, hdiag.trans ?_⟩
  · intro i
    have hd' : star (D i) = D i := by
      have hq : star (q X) = q X := by rw [← map_star, hx.star_eq]
      simpa only [D, Matrix.star_apply] using
        congrArg (fun T : Matrix Ix Ix (Limit d) => T i i) hq
    simp only [IsSelfAdjoint, W, unshift, affine, star_add, star_smul,
      Complex.star_def, Complex.conj_ofReal, star_one, hd']
  · intro i n
    have hu : unshift (center p i) (width Z) (blocks p Z i) = Z i :=
      unshift_shift _ _ (width_pos Z) _
    have ht : (targetTrace d hd (W i ^ n)).re =
        (τ (unshift (center p i) (width Z) (blocks p Z i) ^ n)).re :=
      affine_law (targetTrace d hd) τ.toLinearMap _ _ (hlaw i) n
    rw [hu] at ht
    exact ht
  · apply congrArg Matrix.diagonal
    funext i
    exact (shift_unshift _ _ (width_pos Z) (D i)).symm

end SynchronousBinary.Tsirelson.Dual.Clusters
