import SynchronousBinary.Tsirelson.ScalarTrace

/-! ## Energy inequalities for Lemma 8.1
Use one subprojection for each word, rather than grouping equal costs.
The complementary subprojection has cost H. This replaces the integral of
the flag defect by a finite sum over the words strictly below H. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I K : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

def mass (τ : A →ₗ[ℝ] ℝ) (P W Q : A) : ℝ :=
  τ (star (P * W * Q) * (P * W * Q))

lemma mass_pairing (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    {P Q : A} (p : IsStarProjection P) (q : IsStarProjection Q) (W : A) :
    mass τ P W Q = τ (P * W * Q * star W) := by
  unfold mass
  rw [star_mul, star_mul, p.isSelfAdjoint.star_eq, q.isSelfAdjoint.star_eq]
  calc
    _ = τ (Q * (star W * (P * P) * W * Q)) := by simp only [mul_assoc]
    _ = τ (star W * P * W * (Q * Q)) := by
      rw [p.isIdempotentElem.eq, cyc Q, mul_assoc _ Q Q]
    _ = _ := by rw [q.isIdempotentElem.eq, cyc _ (star W)]; simp only [mul_assoc]

variable [Fintype K]
lemma row_mass (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : K → A) (hp : ∀ u, IsStarProjection (P u)) (hs : ∑ u, P u = 1)
    (W : A) (u : K) :
    (∑ v, mass τ (P u) W (P v)) = τ (P u * (W * star W)) := by
  simp_rw [fun v => mass_pairing τ cyc (hp u) (hp v) W]
  rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, mul_assoc]

lemma col_mass (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : K → A) (hp : ∀ u, IsStarProjection (P u)) (hs : ∑ u, P u = 1)
    (W : A) (v : K) :
    (∑ u, mass τ (P u) W (P v)) = τ (P v * (star W * W)) := by
  simp_rw [fun u => mass_pairing τ cyc (hp u) (hp v) W]
  rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hs, one_mul,
    mul_assoc, cyc W, mul_assoc]

lemma energy_per_label (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : K → A) (hp : ∀ u, IsStarProjection (P u)) (hs : ∑ u, P u = 1)
    (d : K → ℝ) (W : A) (c : ℝ) :
    (∑ u, ∑ v, (c + d u - d v) * mass τ (P u) W (P v)) =
    c * τ (W * star W) + ∑ u, d u * τ (P u * (W * star W - star W * W)) := by
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => d v * mass τ (P u) W (P v))]
  simp_rw [← Finset.mul_sum, row_mass τ cyc P hp hs, col_mass τ cyc P hp hs]
  rw [← map_sum, ← Finset.sum_mul, hs, one_mul]
  simp only [mul_sub, map_sub, Finset.sum_sub_distrib, add_sub_assoc]

variable [Fintype I]
/-- First deficit identity of Lemma 8.1. -/
theorem energy_identity (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : K → A) (hp : ∀ u, IsStarProjection (P u)) (hs : ∑ u, P u = 1)
    (d : K → ℝ) (W : I → A) (c : I → ℝ) (E : A) (r : ℝ)
    (hE : ∀ u, d u = 0 ∨ P u * E = 0)
    (hf : (∑ i, (X W i - Y W i)) = E - r • (1 : A)) :
    (∑ i, ∑ u, ∑ v, (c i + d u - d v) * mass τ (P u) (W i) (P v)) =
    (∑ i, c i * τ (X W i)) - r * ∑ u, d u * τ (P u) := by
  simp_rw [fun i => energy_per_label τ cyc P hp hs d (W i) (c i)]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset K)), sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]
  unfold X Y at hf
  rw [hf, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul]
  rcases hE u with h | h
  · simp [h]
  · rw [h, map_zero]; ring

/-- Triangularity makes each single block's contribution nonnegative. -/
lemma energy_nonneg (τ : A →ₗ[ℝ] ℝ) (pos : ∀ x, 0 ≤ τ (star x * x))
    (P W Q : A) (b : ℝ) (tri : b < 0 → P * W * Q = 0) :
    0 ≤ b * mass τ P W Q := by
  by_cases h : b < 0
  · simp [mass, tri h]
  · exact mul_nonneg (le_of_not_gt h) (pos _)


def levels (w : K → ℝ) (H : ℝ) : Option K → ℝ
  | none => H
  | some u => w u

omit [StarRing A] in
/-- Each subthreshold word contributes its lost trace weighted by the gap
to the threshold. -/
theorem trace_deficit (τ : A →ₗ[ℝ] ℝ) (one : τ 1 = 1)
    (P : Option K → A) (hs : ∑ u, P u = 1) (w : K → ℝ)
    (H η r : ℝ) (hr : r * (Fintype.card K + η) = 1) :
    r * (∑ u, levels w H u * τ (P u)) - r^2 * ((∑ u, w u) + η * H) =
    r * ∑ u, (H - w u) * (r - τ (P (some u))) := by
  have hs' := congrArg τ hs
  rw [map_sum, one, Fintype.sum_option] at hs'
  rw [Fintype.sum_option]
  simp only [levels, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination r * H * hs' - r * H * hr

/-- The word bound, with rigidity of all the subthreshold traces and all
the nonzero-cost transition blocks at equality. -/
theorem word_bound (τ : A →ₗ[ℝ] ℝ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (pos : ∀ x, 0 ≤ τ (star x * x))
    (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (W : I → A) (c : I → ℝ) (E : A) (w : K → ℝ) (H η r : ℝ)
    (hw : ∀ u, w u < H) (hr : r * (Fintype.card K + η) = 1) (rp : 0 < r)
    (hf : (∑ i, (X W i - Y W i)) = E - r • (1 : A))
    (P : Option K → A) (hp : ∀ u, IsStarProjection (P u)) (hs : ∑ u, P u = 1)
    (hE : ∀ u, levels w H u = 0 ∨ P u * E = 0)
    (ht : ∀ u, τ (P (some u)) ≤ r)
    (tri : ∀ i u v, c i + levels w H u < levels w H v → P u * W i * P v = 0) :
    r^2 * ((∑ u, w u) + η * H) ≤ (∑ i, c i * τ (X W i)) ∧
    ((∑ i, c i * τ (X W i)) = r^2 * ((∑ u, w u) + η * H) ↔
      (∀ u, τ (P (some u)) = r) ∧
      (∀ i u v, c i + levels w H u ≠ levels w H v → P u * W i * P v = 0)) := by
  let d := levels w H
  let b := fun i u v => (c i + d u - d v) * mass τ (P u) (W i) (P v)
  let f := fun u => (H - w u) * (r - τ (P (some u)))
  have hb : ∀ i u v, 0 ≤ b i u v := fun i u v =>
    energy_nonneg τ pos _ _ _ _ (fun h => tri i u v (sub_neg.mp h))
  have hbu : ∀ i u, 0 ≤ ∑ v, b i u v :=
    fun i u => Finset.sum_nonneg (fun v _ => hb i u v)
  have hbi : ∀ i, 0 ≤ ∑ u, ∑ v, b i u v :=
    fun i => Finset.sum_nonneg (fun u _ => hbu i u)
  have hbt := Finset.sum_nonneg (s := Finset.univ) fun i _ => hbi i
  have hfu : ∀ u, 0 ≤ f u :=
    fun u => mul_nonneg (sub_nonneg.mpr (hw u).le) (sub_nonneg.mpr (ht u))
  have hft := mul_nonneg rp.le (Finset.sum_nonneg (s := Finset.univ) fun u _ => hfu u)
  have total : (∑ i, c i * τ (X W i)) - r^2 * ((∑ u, w u) + η * H) =
      (∑ i, ∑ u, ∑ v, b i u v) + r * ∑ u, f u := by
    unfold b d f
    rw [energy_identity τ cyc P hp hs (levels w H) W c E r hE hf,
      ← trace_deficit τ one P hs w H η r hr]
    ring
  refine ⟨sub_nonneg.mp (total.symm ▸ add_nonneg hbt hft), ?_⟩
  rw [← sub_eq_zero, total]
  constructor
  · intro he
    have hb0 : (∑ i, ∑ u, ∑ v, b i u v) = 0 := by linarith
    have hf0 : r * (∑ u, f u) = 0 := by linarith
    constructor
    · intro u
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hfu z)).mp
        ((mul_eq_zero.mp hf0).resolve_left rp.ne') u (Finset.mem_univ u)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (sub_pos.mpr (hw u)).ne')).symm
    · intro i u v ne
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hbi j)).mp hb0 i (Finset.mem_univ i)
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hbu i z)).mp hi u (Finset.mem_univ u)
      have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hb i u z)).mp hu v (Finset.mem_univ v)
      exact faith _ ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ne))
  · rintro ⟨tr, raised⟩
    have z : ∀ i u v, b i u v = 0 := by
      intro i u v
      by_cases h : c i + levels w H u = levels w H v
      · simp [b, d, h]
      · simp [b, mass, raised i u v h]
    simp [z, f, tr]


omit [StarRing A] in
/-- Rigidity of the blocks implies the energy intertwining equation. -/
theorem intertwines (P : K → A) (hs : ∑ u, P u = 1) (d : K → ℝ)
    (W : A) (c : ℝ) (raised : ∀ u v, c + d u ≠ d v → P u * W * P v = 0) :
    (c • (1 : A) + ∑ u, d u • P u) * W = W * ∑ u, d u • P u := by
  have he : (∑ u, ∑ v, (c + d u) • (P u * W * P v)) =
      ∑ u, ∑ v, d v • (P u * W * P v) := by
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    by_cases h : c + d u = d v
    · rw [h]
    · rw [raised u v h, smul_zero, smul_zero]
  conv_rhs at he => rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul, mul_one] at he
  simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_mul, hs, one_mul] at he
  simpa only [add_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    one_mul] using he

/-- The commutator conclusion for the full block projection from the
intertwining equations on the column (including the zero-cost label). -/
theorem commutes_blocks [StarModule ℝ A] [DecidableEq I]
    (V : I → A) (c : I → ℝ) (L : A) (hL : IsSelfAdjoint L)
    (lift : ∀ i, (c i • (1 : A) + L) * V i = V i * L) :
    Commute (Matrix.diagonal (fun i => c i • (1 : A) + L)) (blocks V) := by
  change _ * _ = _ * _
  ext i j
  have hs := congrArg star (lift j)
  simp only [star_mul, star_add, star_smul, star_one, star_trivial, hL.star_eq] at hs
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold blocks
  rw [← mul_assoc, lift, mul_assoc, mul_assoc, hs]

end SynchronousBinary.Tsirelson.ScalarTrace
