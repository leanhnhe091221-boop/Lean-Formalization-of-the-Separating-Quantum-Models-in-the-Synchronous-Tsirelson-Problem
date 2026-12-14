import SynchronousBinary.SixPencilObstruction
import SynchronousBinary.CStarNormLift
import SynchronousBinary.MatrixPositivePartTrace
import SynchronousBinary.MatrixOffDiagonalPairing
import SynchronousBinary.TracialWordInput

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section

/-! Three-letter BMV polynomials and their pencil expansion. A multiset is the
multiplicity vector, so it remembers the number of occurrences of each letter
but not their order. The summands themselves are ordered products. -/

namespace SynchronousBinary.Six.Shuffle
open MatrixAnalysis Filter
open scoped Topology ComplexOrder

abbrev Index := Multiset (Fin 3)

def content {r : ℕ} (w : Fin r → Fin 3) : Index := List.ofFn w

@[simp] lemma card_content {r : ℕ} (w : Fin r → Fin 3) : (content w).card = r := by
  simp [content]

def indices (r : ℕ) : Finset Index :=
  Finset.univ.image (@content r)

lemma mem_indices {r : ℕ} {α : Index} (h : α ∈ indices r) : α.card = r := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  exact card_content _

/-- Sum of all words with the specified multiplicities, counting each once. -/
def bmv {A : Type*} [Ring A] (X : Fin 3 → A) (α : Index) : A :=
  ∑ w : Fin α.card → Fin 3 with content w = α, ((List.ofFn w).map X).prod

section
variable {A : Type*} [Ring A]

private lemma bmv_of_card (X : Fin 3 → A) (α : Index) (r : ℕ) (h : α.card = r) :
    bmv X α = ∑ w : Fin r → Fin 3 with content w = α, ((List.ofFn w).map X).prod := by
  subst r
  rfl

private lemma words (X : Fin 3 → A) (r : ℕ) :
    (∑ i, X i)^r = ∑ w : Fin r → Fin 3, ((List.ofFn w).map X).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ih, Finset.sum_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Fin 3)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [List.ofFn_succ, Fin.consEquiv_apply]

variable [Algebra ℝ A]

private lemma word_weight (X : Fin 3 → A) (t : Fin 3 → ℝ) (l : List (Fin 3)) :
    (l.map (fun i => t i • X i)).prod = (l.map t).prod • (l.map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, mul_smul]
    exact smul_comm ..

/-- The scalar variables commute. The three entries of X need not commute. -/
theorem pencil_expansion (X : Fin 3 → A) (t : Fin 3 → ℝ) (r : ℕ) :
    (t 0 • X 0 + t 1 • X 1 + t 2 • X 2)^r =
      ∑ α ∈ indices r, (α.map t).prod • bmv X α := by
  rw [show t 0 • X 0 + t 1 • X 1 + t 2 • X 2 = ∑ i, t i • X i by
    simp [Fin.sum_univ_succ, add_assoc], words]
  symm
  apply Finset.sum_image'
  intro w _
  rw [bmv_of_card X _ r (card_content w), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← (Finset.mem_filter.mp hv).2, word_weight]
  simp [content]

end

/-- A finite, nonempty list of positive-degree tests with a uniform gap.
All tests are evaluated on the same selfadjoint triple in the same dimension.
No bound is placed on the operator norms of the matrices. -/
def Gap {A : Type*} [Ring A] (τ : A → ℂ) (X : Fin 3 → A) : Prop :=
  ∃ F : Finset Index, F.Nonempty ∧ (∀ α ∈ F, 0 < α.card) ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ d : ℕ, 0 < d → ∀ Y : Fin 3 → CMatrix d, (∀ i, IsSelfAdjoint (Y i)) →
      ∃ α ∈ F, ε ≤ ‖τ (bmv X α) - normalizedTrace (bmv Y α)‖

private def tr (d : ℕ) : CMatrix d →ₗ[ℝ] ℝ where
  toFun a := (normalizedTrace a).re
  map_add' a b := by simp
  map_smul' c a := by
    rw [← Complex.coe_smul, normalizedTrace_smul]
    simp

def pencil {A : Type*} [Ring A] [Algebra ℝ A] (X : Fin 3 → A) (t : Fin 3 → ℝ) : A :=
  t 0 • X 0 + t 1 • X 1 + t 2 • X 2

/-- Approximation of every finite list gives one sequence fitting all real
directions simultaneously. We include all degrees from 1 to n+1 at step n. -/
theorem sequence_of_no_gap (M : FiniteModel) (X : Fin 3 → M.algebra.toStarSubalgebra)
    (h : ¬ Gap M.trace X) :
    ∃ (d : ℕ → ℕ), (∀ n, 0 < d n) ∧ ∃ Y : (n : ℕ) → Fin 3 → CMatrix (d n),
      (∀ n i, IsSelfAdjoint (Y n i)) ∧ ∀ (t : Fin 3 → ℝ) (r : ℕ),
        Tendsto (fun n => (normalizedTrace (pencil (Y n) t ^ r)).re) atTop
          (𝓝 (M.trace (pencil X t ^ r)).re) := by
  classical
  let F (n : ℕ) := (Finset.range (n+1)).biUnion (fun r => indices (r+1))
  have mem (r n : ℕ) (h : r ≤ n) {α} (ha : α ∈ indices (r+1)) : α ∈ F n :=
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ha⟩
  have hn (n : ℕ) : (F n).Nonempty :=
    ⟨_, mem 0 n (Nat.zero_le _) (Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ => 0)))⟩
  have hp (n : ℕ) (α) (ha : α ∈ F n) : 0 < α.card := by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp ha
    rw [mem_indices hr]
    omega
  unfold Gap at h
  push Not at h
  choose d hd Y hY fit using fun n => h (F n) (hn n) (hp n) (1 / ((n:ℝ)+1)) (by positivity)
  refine ⟨d, hd, Y, hY, fun t r => ?_⟩
  cases r with
  | zero =>
    have (n : ℕ) : NeZero (d n) := ⟨(hd n).ne'⟩
    simp [M.normalized, normalizedTrace_one]
  | succ r =>
    let τ := realPartTrace M.trace.toLinearMap
    have lim (α) (ha : α ∈ indices (r+1)) :
        Tendsto (fun n => tr (d n) (bmv (Y n) α)) atTop (𝓝 (τ (bmv X α))) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_ge_atTop r,
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with n hr he
      rw [Real.dist_eq, abs_sub_comm]
      exact (by simpa only [Complex.sub_re] using!
        Complex.abs_re_le_norm (M.trace (bmv X α) - normalizedTrace (bmv (Y n) α)) :
        |τ (bmv X α) - tr (d n) (bmv (Y n) α)| ≤ _).trans_lt
          ((fit n α (mem _ _ hr ha)).trans he)
    change Tendsto (fun n => tr (d n) (pencil (Y n) t ^ (r+1))) atTop (𝓝 (τ (pencil X t ^ (r+1))))
    simp only [pencil, pencil_expansion, map_sum, map_smul, smul_eq_mul]
    exact tendsto_finsetSum _ fun α ha => (lim α ha).const_mul _

end SynchronousBinary.Six.Shuffle

/-! Truncating a selfadjoint matrix sequence in normalized Hilbert–Schmidt
norm. Each even moment can have its own convergence rate. -/
namespace SynchronousBinary.Six.Shuffle
open MatrixAnalysis Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

private lemma clamp_scalar (t : ℝ) (k : ℕ) :
    (t - realNormClamp 2 t)^2 ≤ (1/4 : ℝ)^k * t^(2*k+2) := by
  rw [pow_add,pow_mul,←mul_assoc,←mul_pow]
  by_cases small : ‖t‖ ≤ 2
  · rw [realNormClamp_eq_self _ _ small,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [Real.norm_eq_abs,not_le,lt_abs] at small
  have hi : 1 ≤ (1/4 : ℝ) * t^2 := by rcases small with h | h <;> nlinarith
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ hi))
  unfold realNormClamp
  rcases small with h | h
  · rw [min_eq_left h.le,max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
    nlinarith
  · have low : t ≤ -2 := by linarith
    rw [min_eq_right (show t ≤ 2 by linarith),max_eq_left low]
    nlinarith

lemma clamp_estimate {d : ℕ} (X : CMatrix d) (hX : IsSelfAdjoint X) (k : ℕ) :
    hsNorm (X - cstarNormClamp 2 X)^2 ≤
      (1/4 : ℝ)^k * (normalizedTrace (X^(2*k+2))).re := by
  have bound : cfc (fun t : ℝ => (t - realNormClamp 2 t)^2) X ≤
      cfc (fun t : ℝ => (1/4 : ℝ)^k * t^(2*k+2)) X :=
    cfc_mono (fun t _ => clamp_scalar t k)
      (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)
  rw [cfc_pow (fun t : ℝ => t - realNormClamp 2 t) 2 X
      (X.finite_real_spectrum.continuousOn _) hX,
      cfc_sub (fun t : ℝ => t) (realNormClamp 2) X
        (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ X hX,cfc_const_mul _ _ X (X.finite_real_spectrum.continuousOn _),
      cfc_pow_id (R := ℝ) X _ hX] at bound
  have adj := hX.sub (cstarNormClamp_selfAdjoint 2 X)
  let Z := X - cstarNormClamp 2 X
  have h := normalizedTrace_re_mono bound
  change (normalizedTrace (Z^2)).re ≤
    (normalizedTrace ((((1/4 : ℝ)^k : ℝ) : ℂ) • (X^(2*k+2)))).re at h
  rw [sq,show Z*Z = star Z*Z by rw [adj.star_eq],normalizedTrace_gram,
    Complex.ofReal_re,normalizedTrace_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact h

/-- If the limiting even moments are those of a contraction, clipping to
`[-2,2]` changes the matrices by a vanishing normalized Hilbert–Schmidt norm. -/
theorem clamp_limit {d : ℕ → ℕ} (X : (n : ℕ) → CMatrix (d n))
    (hX : ∀ n, IsSelfAdjoint (X n))
    (h : ∀ k : ℕ, ∃ a : ℝ, a ≤ 1 ∧
      Tendsto (fun n => (normalizedTrace (X n ^ (2*k+2))).re) atTop (𝓝 a)) :
    Tendsto (fun n => hsNorm (X n - cstarNormClamp 2 (X n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2/2 by positivity)
    (by norm_num : (1/4 : ℝ) < 1)
  obtain ⟨a,ha,lim⟩ := h k
  filter_upwards [lim.eventually_lt_const (show a < 2 by linarith)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hsNorm_nonneg _)]
  have b := (clamp_estimate (X n) (hX n) k).trans_lt
    (mul_lt_mul_of_pos_left hn (by positivity : 0 < (1/4 : ℝ)^k))
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (b.trans (by linarith only [hk]))

end SynchronousBinary.Six.Shuffle

/-! Truncation preserves the limiting pencil moments. Telescope the powers
of each real linear combination. This only requires Cauchy–Schwarz, since
the untruncated powers have convergent second moments and the truncated
powers have uniformly bounded operator norms. -/

namespace SynchronousBinary.Six.Shuffle
open MatrixAnalysis Filter
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {d : ℕ → ℕ}

private lemma hs_power {D : ℕ} (X : CMatrix D) (h : IsSelfAdjoint X) (i : ℕ) :
    hsNorm (X^i) = Real.sqrt (normalizedTrace (X^(i+i))).re := by
  rw [pow_add, show X^i * X^i = star (X^i) * X^i by rw [(h.pow i).star_eq]]
  rw [normalizedTrace_gram, Complex.ofReal_re, Real.sqrt_sq (hsNorm_nonneg _)]

private lemma step_bound {D : ℕ} [NeZero D] (X Y : CMatrix D) (hX : IsSelfAdjoint X)
    (L : ℝ) (bound : ‖Y‖ ≤ L) (i j : ℕ) :
    ‖(normalizedTrace (X^(i+1)*Y^j)).re - (normalizedTrace (X^i*Y^(j+1))).re‖ ≤
      hsNorm (X^i) * (hsNorm (X-Y) * L^j) := by
  rw [Real.norm_eq_abs, ← Complex.sub_re, ← normalizedTrace_sub, pow_succ, pow_succ' Y,
    mul_assoc, ← mul_sub, ← sub_mul]
  have h := abs_normalizedTrace_pairing_re_le (X^i) ((X-Y)*Y^j)
  rw [(hX.pow i).star_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (hsNorm_nonneg _)
  exact (hsNorm_mul_le_right _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_pow_le Y j).trans (pow_le_pow_left₀ (norm_nonneg _) bound j)) (hsNorm_nonneg _))

/-- If X and Y differ by o(1) in normalized Hilbert–Schmidt norm,
all moments of X converge, and Y is bounded, then the moments of Y
converge to the same limits. No operator bound on X is used. -/
theorem transfer_powers (hd : ∀ n, 0 < d n) (X Y : (n : ℕ) → CMatrix (d n))
    (hX : ∀ n, IsSelfAdjoint (X n)) (L : ℝ) (bound : ∀ n, ‖Y n‖ ≤ L)
    (a : ℕ → ℝ) (raw : ∀ i, Tendsto (fun n => (normalizedTrace (X n ^ i)).re) atTop (𝓝 (a i)))
    (close : Tendsto (fun n => hsNorm (X n - Y n)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (normalizedTrace (Y n ^ k)).re) atTop (𝓝 (a k)) := by
  have hs (i) : Tendsto (fun n => hsNorm (X n ^ i)) atTop (𝓝 (Real.sqrt (a (i+i)))) := by
    simp_rw [fun n => hs_power (X n) (hX n) i]
    exact (raw _).sqrt
  let v (i j n : ℕ) := (normalizedTrace (X n ^ i * Y n ^ j)).re
  have step (i j : ℕ) : Tendsto (fun n => v (i+1) j n - v i (j+1) n) atTop (𝓝 0) := by
    have b := (hs i).mul (close.mul_const (L^j))
    rw [zero_mul, mul_zero] at b
    have (n : ℕ) : NeZero (d n) := ⟨(hd n).ne'⟩
    exact squeeze_zero_norm (fun n => step_bound (X n) (Y n) (hX n) L (bound n) i j) b
  have mixed (j i : ℕ) : Tendsto (v i j) atTop (𝓝 (a (i+j))) := by
    induction j generalizing i with
    | zero => simpa [v] using raw i
    | succ j ih =>
      have h := (ih (i+1)).sub (step i j)
      rwa [show i+1+j = i+(j+1) by omega, sub_zero, show
        (fun n => v (i+1) j n - (v (i+1) j n - v i (j+1) n)) = v i (j+1) by
          funext n; ring] at h
  simpa [v] using mixed k 0

/-- Linear combinations of three perturbations converging to zero in 2-norm. -/
lemma pencil_close (X Y : (n : ℕ) → Fin 3 → CMatrix (d n))
    (h : ∀ i, Tendsto (fun n => hsNorm (X n i - Y n i)) atTop (𝓝 0)) (t : Fin 3 → ℝ) :
    Tendsto (fun n => hsNorm (pencil (X n) t - pencil (Y n) t)) atTop (𝓝 0) := by
  let δ (i : Fin 3) (n : ℕ) := t i • (X n i - Y n i)
  have lim (i) : Tendsto (fun n => hsNorm (δ i n)) atTop (𝓝 0) := by
    simp only [δ, ← Complex.coe_smul, hsNorm_smul]
    simpa using (h i).const_mul ‖(t i : ℂ)‖
  apply squeeze_zero (fun _ => hsNorm_nonneg _)
    (g := fun n => hsNorm (δ 0 n) + hsNorm (δ 1 n) + hsNorm (δ 2 n))
  · intro n
    rw [show pencil (X n) t - pencil (Y n) t = δ 0 n + δ 1 n + δ 2 n by
      simp only [pencil, δ, smul_sub]; abel]
    exact (hsNorm_add_le _ _).trans (add_le_add_left (hsNorm_add_le _ _) _)
  · simpa using ((lim 0).add (lim 1)).add (lim 2)

end SynchronousBinary.Six.Shuffle

/-! The selfadjoint matrix formulation in §3.2. Simultaneous approximation
of finite lists of shuffle-word traces, without any bound on matrix norms,
would give a single tracial matrix ultraproduct realizing every pencil law. -/
namespace SynchronousBinary.Six.Shuffle
open MatrixAnalysis Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private lemma axis {A : Type*} [Ring A] [Algebra ℝ A] (X : Fin 3 → A) (i : Fin 3) :
    pencil X (Pi.single i 1) = X i := by
  fin_cases i <;> simp [pencil, Fin.ext_iff]

private lemma sa {D : ℕ} (Y : Fin 3 → CMatrix D)
    (h : ∀ i, IsSelfAdjoint (Y i)) (t : Fin 3 → ℝ) : IsSelfAdjoint (pencil Y t) :=
  (((IsSelfAdjoint.all _).smul (h 0)).add
    ((IsSelfAdjoint.all _).smul (h 1))).add ((IsSelfAdjoint.all _).smul (h 2))

private lemma pencil_bound {D : ℕ} (Y : Fin 3 → CMatrix D)
    (h : ∀ i, ‖Y i‖ ≤ 2) (t : Fin 3 → ℝ) :
    ‖pencil Y t‖ ≤ ‖t 0‖*2 + ‖t 1‖*2 + ‖t 2‖*2 := by
  have b (i : Fin 3) : ‖t i • Y i‖ ≤ ‖t i‖*2 := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (b 0) (b 1))) (b 2))

private theorem bounded_realization (M : FiniteModel) (X : Fin 3 → M.algebra.toStarSubalgebra)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Z : (n : ℕ) → Fin 3 → CMatrix (d n))
    (adj : ∀ n i, IsSelfAdjoint (Z n i)) (bound : ∀ n i, ‖Z n i‖ ≤ 2)
    (lim : ∀ t r, Tendsto (fun n => (normalizedTrace (pencil (Z n) t ^ r)).re) atTop
      (𝓝 (M.trace (pencil X t ^ r)).re)) :
    MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) (X 0) (X 1) (X 2) := by
  let U := hyperfilter ℕ
  let F := (matrixFiniteEmbedding d hd U).comp (matrixQuotientStarAlgHom d (U : Filter ℕ))
  let B (i : Fin 3) : BoundedMatrixSequence d :=
    ⟨fun n => Z n i, 2, by norm_num, fun n => bound n i⟩
  have hb (i) : IsSelfAdjoint (B i) := Subtype.ext (funext fun n => (adj n i).star_eq)
  refine ⟨d, hd, U, Nat.hyperfilter_le_atTop, F (B 0), F (B 1), F (B 2),
    (hb 0).map F, (hb 1).map F, (hb 2).map F, ?_⟩
  intro u v s r
  let W := ((u : ℂ) • B 0 + (v : ℂ) • B 1 + (s : ℂ) • B 2)^r
  have limW : Tendsto (fun n => (normalizedTrace (W.val n)).re) atTop
      (𝓝 (M.trace ((u • X 0 + v • X 1 + s • X 2)^r)).re) := by
    apply (lim ![u,v,s] r).congr'
    filter_upwards with n
    change (normalizedTrace ((u • Z n 0 + v • Z n 1 + s • Z n 2)^r)).re =
      (normalizedTrace (((u : ℂ) • Z n 0 + (v : ℂ) • Z n 1 + (s : ℂ) • Z n 2)^r)).re
    simp only [Complex.coe_smul]
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    (matrixFinite_representative_trace_tendsto d hd U W)
  have he : F W = (u • F (B 0) + v • F (B 1) + s • F (B 2))^r := by
    simp only [W, map_pow, map_add, map_smul]
    simp only [Complex.coe_smul]
  change _ = (matrixFiniteTrace d hd U ((u • F (B 0) + v • F (B 1) + s • F (B 2))^r)).re
  rw [← he]
  exact tendsto_nhds_unique (limW.mono_left Nat.hyperfilter_le_atTop) hlim

/-- No bound on matrix approximants is assumed. For a contractive source,
the three coordinate directions alone give the necessary tail control. -/
theorem realizable_of_no_gap (M : FiniteModel) (X : Fin 3 → M.algebra.toStarSubalgebra)
    (contract : ∀ i, ‖X i‖ ≤ 1) (h : ¬ Gap M.trace X) :
    MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) (X 0) (X 1) (X 2) := by
  obtain ⟨d, hd, Y, hY, lim⟩ := sequence_of_no_gap M X h
  let Z (n : ℕ) (i : Fin 3) := cstarNormClamp 2 (Y n i)
  have bound (n i) : ‖Z n i‖ ≤ 2 := cstarNormClamp_norm_le 2 (by norm_num) _
  have close (i) : Tendsto (fun n => hsNorm (Y n i - Z n i)) atTop (𝓝 0) := by
    apply clamp_limit (fun n => Y n i) (fun n => hY n i)
    intro k
    refine ⟨(M.trace (X i ^ (2*k+2))).re, ?_, by simpa only [axis] using lim (Pi.single i 1) (2*k+2)⟩
    apply (Complex.re_le_norm _).trans
    apply (TracialWords.normalized_positive_map_norm_le M.trace M.normalized _).trans
    have : Nontrivial M.algebra.toStarSubalgebra := ⟨1, 0, fun e => by
      have hh := M.normalized
      rw [e, map_zero] at hh
      exact zero_ne_one hh⟩
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (contract i))
  apply bounded_realization M X d hd Z (fun _ _ => cstarNormClamp_selfAdjoint _ _) bound
  intro t r
  exact transfer_powers hd (fun n => pencil (Y n) t) (fun n => pencil (Z n) t)
    (fun n => sa _ (hY n) t) _ (fun n => pencil_bound _ (bound n) t)
    (fun k => (M.trace (pencil X t ^ k)).re) (lim t) (pencil_close Y Z close t) r

/-- Theorem 3.4, for every obstructed triple of contractions. The obstruction
is stated in terms of all real pencil moments, as in §3.1. -/
theorem gap_of_obstructed_pencil (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (bad : ¬ MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) a b c) :
    Gap M.trace ![a,b,c] := by
  by_contra h
  apply bad
  apply realizable_of_no_gap M ![a,b,c] _ h
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

end SynchronousBinary.Six.Shuffle
