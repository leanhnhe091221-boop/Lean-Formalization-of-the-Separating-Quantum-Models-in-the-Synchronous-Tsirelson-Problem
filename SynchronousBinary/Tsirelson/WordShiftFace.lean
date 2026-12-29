import SynchronousBinary.Tsirelson.WordShiftBlocks
import SynchronousBinary.Tsirelson.WordShiftScores
import SynchronousBinary.Tsirelson.ScalarTraceComparison

/-! Proposition 9.1. Passage to the minimizing face. The matrix dimensions
may depend on the scale. The spectral velocities and the entire polarized
kernel may vary, and need only converge coefficientwise. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter ScalarTrace
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

theorem two_scale_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {t F G ε : ι → ℝ} {a b f g : ℝ}
    (ht : Tendsto t l (𝓝 0)) (tp : ∀ᶠ n in l, 0 < t n)
    (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) (he : Tendsto ε l (𝓝 0))
    (ha : ∀ᶠ n in l, a ≤ F n)
    (h : ∀ᶠ n in l, 2 * (F n - a) + t n * G n ≤ t n * (b + ε n)) :
    f = a ∧ g ≤ b := by
  have h₁ := le_of_tendsto_of_tendsto ((hf.sub_const a).const_mul 2 |>.add (ht.mul hg))
    (ht.mul (he.const_add b)) h
  have h₂ : a ≤ f := ge_of_tendsto hf ha
  refine ⟨by linarith, ?_⟩
  rw [← add_zero b]
  apply le_of_tendsto_of_tendsto hg (he.const_add b)
  filter_upwards [h, ha, tp] with n hn hn' hp
  apply le_of_mul_le_mul_left _ hp
  exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hn'))).trans hn

namespace Shift
variable {I : Type*} [Fintype I]

def optimum (c : I → ℝ) (H η r : ℝ) [Fintype (Lower c H)] :=
  r^2 * ((∑ u : Lower c H, ScalarTrace.cost c u.val) + η * H)

variable (C : ℕ → MatrixState U)

theorem shift_second_limit (P : ∀ n, Matrix (Option I) (Option I) (C n).A)
    (Q : Matrix (Option I) (Option I) (limit C).A)
    (h₁ : ∀ i j, Tendsto (fun n => (C n).real (P n i j)) (U : Filter ℕ)
      (𝓝 ((limit C).real (Q i j))))
    (h₂ : ∀ i j k l, Tendsto (fun n => (C n).real (P n i j * P n k l)) (U : Filter ℕ)
      (𝓝 ((limit C).real (Q i j * Q k l))))
    {K : ShiftKernel (Option I)} {K' : ℕ → ShiftKernel (Option I)}
    {f : I → ℝ} {f' : ℕ → I → ℝ}
    (hK : ∀ i j k l, Tendsto (fun n => K' n i j k l) (U : Filter ℕ) (𝓝 (K i j k l)))
    (hf : ∀ i, Tendsto (fun n => f' n i) (U : Filter ℕ) (𝓝 (f i))) :
    Tendsto (fun n => shiftSecond (C n).real (K' n) (f' n) (P n)) (U : Filter ℕ)
      (𝓝 (shiftSecond (limit C).real K f Q)) := by
  unfold shiftSecond shiftLinear shiftQuadratic
  exact (tendsto_finsetSum _ fun i _ => (hf i).mul (h₁ _ _)).add
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
        (hK i j k l).mul (h₂ i j k l))

variable [DecidableEq I]

/-- The limit projection minimizes the unperturbed objective, commutes
with the cost-plus-energy operator, and wins the second-order comparison. -/
theorem minimizing_limit (c : I → ℝ) (hc : ∀ i, 0 < c i) (H η r : ℝ) (hH : 0 < H)
    [Fintype (Lower c H)] (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (P : ∀ n, Matrix (Option I) (Option I) (C n).A)
    (hp : ∀ n, IsStarProjection (P n))
    (hs : ∀ n, (∑ i, P n i i) = (1-r) • (1 : (C n).A))
    {t ε : ℕ → ℝ} {K : ShiftKernel (Option I)} {K' : ℕ → ShiftKernel (Option I)}
    {f : I → ℝ} {f' : ℕ → I → ℝ} {b : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (tp : ∀ n, 0 < t n)
    (hK : ∀ i j k l, Tendsto (fun n => K' n i j k l) atTop (𝓝 (K i j k l)))
    (hf : ∀ i, Tendsto (fun n => f' n i) atTop (𝓝 (f i)))
    (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 2 * (shiftLinear (C n).real c (P n) - optimum c H η r) +
      t n * shiftSecond (C n).real (K' n) (f' n) (P n) ≤ t n * (b + ε n)) :
    ∃ Q : Matrix (Option I) (Option I) (limit C).A, IsStarProjection Q ∧
      (∑ i, Q i i) = (1-r) • (1 : (limit C).A) ∧
      shiftLinear (limit C).real c Q = optimum c H η r ∧
      shiftSecond (limit C).real K f Q ≤ b ∧
      ∃ L : (limit C).A, IsSelfAdjoint L ∧
        Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : (limit C).A) + L)) Q := by
  obtain ⟨Q,hQ,hsQ,h₁,h₂⟩ := projection_limit C P hp hs
  have hlin : Tendsto (fun n => shiftLinear (C n).real c (P n)) (U : Filter ℕ)
      (𝓝 (shiftLinear (limit C).real c Q)) :=
    tendsto_finsetSum _ fun i _ => (h₁ (some i) (some i)).const_mul (c i)
  have hsec := shift_second_limit C P Q h₁ h₂
    (fun i j k l => (hK i j k l).mono_left Nat.hyperfilter_le_atTop)
    (fun i => (hf i).mono_left Nat.hyperfilter_le_atTop)
  have hlow (n : ℕ) : optimum c H η r ≤ shiftLinear (C n).real c (P n) :=
    (projection_bound (C n).M (C n).factor (C n).τ (C n).unit (C n).tr (C n).faithful
      c hc H η r hH hr rp (P n) (hp n) (hs n)).1
  obtain ⟨eq,le⟩ := two_scale_limit (ht.mono_left Nat.hyperfilter_le_atTop)
    (Eventually.of_forall tp) hlin hsec (he.mono_left Nat.hyperfilter_le_atTop)
    (Eventually.of_forall hlow) (h.filter_mono Nat.hyperfilter_le_atTop)
  refine ⟨Q,hQ,hsQ,eq,le,?_⟩
  exact (projection_bound (limit C).M (limit C).factor (limit C).τ (limit C).unit (limit C).tr
    (limit C).faithful c hc H η r hH hr rp Q hQ hsQ).2 eq

end Shift
end SynchronousBinary.Tsirelson.Word
