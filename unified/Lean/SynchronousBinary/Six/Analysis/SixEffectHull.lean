import SynchronousBinary.Six.Clocks.SixChargeCompression
import SynchronousBinary.Matrix.Spectral.MatrixPositivePartTrace

/-! Compact numerical data for the large dummy-outcome limit. Base effects need
only be positive contractions, supported on their projection flags. In particular,
we do not assume the flags are orthogonal. Zero total squared error forces *all*
effect moments in a limit point to equal weighted projection moments. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
variable {I : Type*} [Fintype I]

abbrev EffectData (I : Type*) := Moments I × (I → ℝ) × Moments I

def effectData {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (T Q : I → A) : EffectData I :=
  (fun i j => τ (T i*T j), fun i => τ (T i), fun i j => τ (Q i*Q j))

def effectHull (I : Type*) := closure {v : EffectData I | ∃ d : ℕ, 0 < d ∧ ∃ T Q : I → CMatrix d,
  (∀ i, 0 ≤ T i) ∧ (∀ i, T i ≤ 1) ∧ (∀ i, IsStarProjection (Q i)) ∧ (∀ i, Q i*T i = T i) ∧
  v = effectData (mTrace d) T Q}

def flagError (t : I → ℝ) (v : EffectData I) (i : I) := v.1 i i - 2*t i*v.2.1 i + t i^2*v.2.2 i i

lemma mTrace_pair_bounds {d : ℕ} (hd : 0 < d) {A B : CMatrix d} (hA : 0 ≤ A) (hA' : A ≤ 1)
    (hB : 0 ≤ B) (hB' : B ≤ 1) : 0 ≤ mTrace d (A*B) ∧ mTrace d (A*B) ≤ 1 := by
  have pos (X Y : CMatrix d) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ mTrace d (X*Y) := by
    rw [mTrace_norm]; exact (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hx hy)).1
  refine ⟨pos _ _ hA hB, ?_⟩
  have h := pos _ _ hA (sub_nonneg.mpr hB')
  rw [mul_sub, mul_one, map_sub] at h
  have hu : mTrace d A ≤ mTrace d 1 := matrixTraceReal_mono d hA'
  rw [mTrace_one hd] at hu
  linarith

lemma effectHull_compact (I : Type*) : IsCompact (effectHull I) := by
  apply (isCompact_Icc : IsCompact (Icc (0 : EffectData I) 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨d, hd, T, Q, hp, hu, hQ, _, rfl⟩
  have e (i j) := mTrace_pair_bounds hd (hp i) (hu i) (hp j) (hu j)
  have p (i j) := mTrace_pair_bounds hd (hQ i).nonneg (hQ i).le_one (hQ j).nonneg (hQ j).le_one
  have m (i) : 0 ≤ mTrace d (T i) ∧ mTrace d (T i) ≤ 1 := by
    simpa only [mul_one] using mTrace_pair_bounds hd (hp i) (hu i) (B := 1) zero_le_one le_rfl
  exact ⟨⟨fun i j => (e i j).1, fun i => (m i).1, fun i j => (p i j).1⟩,
    ⟨fun i j => (e i j).2, fun i => (m i).2, fun i j => (p i j).2⟩⟩

omit [Fintype I] in
private theorem flagError_actual {d : ℕ} (T Q : I → CMatrix d) (ht : ∀ i, 0 ≤ T i)
    (hq : ∀ i, IsStarProjection (Q i)) (fix : ∀ i, Q i*T i=T i) (t : I → ℝ) (i : I) :
    flagError t (effectData (mTrace d) T Q) i = hsNorm (T i-t i • Q i)^2 := by
  let D := T i-t i • Q i
  have sa : IsSelfAdjoint D := (ht i).isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (hq i).isSelfAdjoint)
  have g : mTrace d (D*D) = hsNorm D^2 := by
    rw [mTrace_norm, show D*D = star D*D by rw [sa.star_eq], normalizedTrace_gram, Complex.ofReal_re]
  change _ = hsNorm D^2
  rw [← g]
  simp only [flagError, effectData, D, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, map_sub,
    map_smul, smul_eq_mul, (hq i).isIdempotentElem.eq, fix, mTrace_apply, matrixTraceReal_mul_comm d (T i) (Q i)]
  ring

private theorem abs_trace_le_hs {d : ℕ} [NeZero d] (A : CMatrix d) : |mTrace d A| ≤ hsNorm A := by
  rw [mTrace_norm]; exact (Complex.abs_re_le_norm _).trans (norm_normalizedTrace_le_hsNorm _)

/-- This realizes the equality case of the support charge without identifying an
abstract limiting trace with a finite-dimensional one. -/
theorem effectHull_rigidity (t : I → ℝ) {v : EffectData I} (hv : v ∈ effectHull I) :
    (∀ i, 0 ≤ flagError t v i) ∧ MatrixApproximable v.2.2 ∧
    ((∀ i, flagError t v i = 0) →
      (∀ i, v.2.1 i = t i*v.2.2 i i) ∧ (∀ i j, v.1 i j = t i*t j*v.2.2 i j)) := by
  classical
  let Holds (w : EffectData I) := (∀ i, 0 ≤ flagError t w i) ∧ MatrixApproximable w.2.2 ∧
    (∀ i, |w.2.1 i-t i*w.2.2 i i| ≤ Real.sqrt (flagError t w i)) ∧
    ∀ i j, |w.1 i j-t i*t j*w.2.2 i j| ≤ Real.sqrt (flagError t w i)+|t i| *Real.sqrt (flagError t w j)
  have closed : IsClosed {w | Holds w} := by
    have h₁ : IsClosed {w : EffectData I | ∀ i, 0 ≤ flagError t w i} := by
      simp only [ofPred_forall]; apply isClosed_iInter; intro i; apply isClosed_le continuous_const; unfold flagError; fun_prop
    have h₂ : IsClosed {w : EffectData I | ∀ i, |w.2.1 i-t i*w.2.2 i i| ≤ Real.sqrt (flagError t w i)} := by
      simp only [ofPred_forall]; apply isClosed_iInter; intro i; apply isClosed_le <;> (try unfold flagError) <;> fun_prop
    have h₃ : IsClosed {w : EffectData I | ∀ i j, |w.1 i j-t i*t j*w.2.2 i j| ≤ Real.sqrt (flagError t w i)+|t i| *Real.sqrt (flagError t w j)} := by
      simp only [ofPred_forall]; apply isClosed_iInter; intro i; apply isClosed_iInter; intro j; apply isClosed_le <;> (try unfold flagError) <;> fun_prop
    exact h₁.inter ((matrixApproximable_isClosed.preimage (continuous_snd.comp continuous_snd)).inter (h₂.inter h₃))
  have data : Holds v := by
    apply closure_minimal _ closed hv
    rintro _ ⟨d, hd, T, Q, ht, hu, hp, hf, rfl⟩
    let : NeZero d := ⟨hd.ne'⟩
    have err := flagError_actual T Q ht hp hf t
    have normE (i) : matrixOpNorm (T i) ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (T i) (ht i)).mpr (hu i)
    let D (i : I) := T i-t i • Q i
    have sqrtE (i) : Real.sqrt (flagError t (effectData (mTrace d) T Q) i) = hsNorm (D i) := by
      rw [err, Real.sqrt_sq (hsNorm_nonneg _)]
    refine ⟨fun i => (err i).symm ▸ sq_nonneg _, matrixRealizable_approximable _ ⟨d,hd,Q,
      fun i => ⟨(hp i).isIdempotentElem.eq, (hp i).isSelfAdjoint.isHermitian.eq⟩,rfl⟩, ?_, ?_⟩
    · intro i; rw [sqrtE]; simpa only [effectData, D, map_sub, map_smul, smul_eq_mul, (hp i).isIdempotentElem.eq]
        using abs_trace_le_hs (D i)
    · intro i j; rw [sqrtE, sqrtE]
      have diff : T i*T j-(t i*t j) • (Q i*Q j) = D i*T j + (t i • Q i)*D j := by
        simp only [D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]; module
      have ni : |mTrace d (D i*T j)| ≤ hsNorm (D i) := (abs_trace_le_hs _).trans
        ((hsNorm_mul_le_right _ _).trans (by simpa using mul_le_mul_of_nonneg_left (normE j) (hsNorm_nonneg (D i))))
      have nj : |mTrace d ((t i • Q i)*D j)| ≤ |t i| *hsNorm (D j) := (abs_trace_le_hs _).trans
        ((hsNorm_mul_le_left _ _).trans (mul_le_mul_of_nonneg_right (by
          change ‖t i • Q i‖ ≤ |t i|; rw [norm_smul, Real.norm_eq_abs];
          simpa using mul_le_mul_of_nonneg_left (IsStarProjection.norm_le _ (hp i)) (abs_nonneg (t i))) (hsNorm_nonneg _)))
      change |mTrace d (T i*T j)-t i*t j*mTrace d (Q i*Q j)| ≤ _
      rw [← smul_eq_mul (a := t i*t j), ← map_smul, ← map_sub, diff, map_add]
      exact (abs_add_le ..).trans (add_le_add ni nj)
  obtain ⟨hn,hp,hm,hpair⟩ := data
  refine ⟨hn,hp,fun h => ⟨fun i => ?_,fun i j => ?_⟩⟩
  · simpa only [h, Real.sqrt_zero, abs_nonpos_iff, sub_eq_zero] using hm i
  · simpa only [h, Real.sqrt_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] using hpair i j

end SynchronousBinary.Six
