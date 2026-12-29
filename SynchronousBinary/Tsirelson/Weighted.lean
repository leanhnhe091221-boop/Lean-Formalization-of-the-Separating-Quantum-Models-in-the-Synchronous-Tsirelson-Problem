import SynchronousBinary.MatrixProjectionSequence
import SynchronousBinary.MatrixUltratrace
import SynchronousBinary.TracialMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic

/-! Section 18.1. Positive weights on odd cycles, elimination of a path of length
three, and the common quantile construction inside a matrix tracial ultraproduct. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter
open scoped Topology
open Fin.CommRing

/-- Exact positive diagonal congruence on an odd cycle. -/
theorem odd_scaling {n : ℕ} [NeZero n] (hn : Odd n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ i, a i * a (i + 1) * w i = 1 := by
  let b (i : Fin n) (k : ℕ) := (-1 : ℝ)^k * Real.log (w (i + (k : Fin n)))
  let L (i : Fin n) := ∑ k ∈ Finset.range n, b i k
  have hL (i : Fin n) : L i + L (i+1) = 2 * Real.log (w i) := by
    have hb (k : ℕ) : b i k + b (i+1) k = b i k - b i (k+1) := by
      simp only [b, pow_succ, Nat.cast_add, Nat.cast_one, add_assoc i, add_comm (1 : Fin n)]
      ring
    unfold L
    rw [← Finset.sum_add_distrib]
    simp_rw [hb]
    rw [Finset.sum_range_sub']
    simp [b, hn.neg_one_pow]
    ring
  refine ⟨fun i => Real.exp (-(L i)/2), fun _ => Real.exp_pos _, ?_⟩
  intro i
  rw [← Real.exp_add, show -L i/2 + -L (i+1)/2 = -Real.log (w i) by linarith [hL i],
    Real.exp_neg, Real.exp_log (hw i), inv_mul_cancel₀ (hw i).ne']

/-- Completing the square for eliminating the two internal vertices.
The residual mixed coefficient is 2/3, hence the new edge has weight 1/3. -/
theorem eliminate_path (x u v y : ℝ) :
    2*x*u + 2*u^2 + 2*u*v + 2*v^2 + 2*v*y =
      let p := u + (2*x-y)/3
      let q := v + (2*y-x)/3
      p^2 + q^2 + (p+q)^2 - 2/3*(x^2+y^2) + 2*(1/3)*x*y := by
  dsimp
  ring

/-- Initial intervals in a diagonal matrix. -/
def initial (d : ℕ) (p : ℝ) : CMatrix d :=
  Matrix.diagonal fun i => if i.val < ⌊p*d⌋₊ then 1 else 0

theorem initial_mul (d : ℕ) (p q : ℝ) :
    initial d p * initial d q = initial d (min p q) := by
  unfold initial
  rw [Matrix.diagonal_mul_diagonal, min_mul_of_nonneg _ _ (Nat.cast_nonneg _),
    (Nat.floor_mono (R := ℝ)).map_min]
  congr 1
  funext i
  simp only [lt_min_iff]
  split_ifs <;> norm_num <;> tauto

theorem initial_proj (d : ℕ) (p : ℝ) : IsStarProjection (initial d p) := by
  constructor
  · exact (initial_mul d p p).trans (by rw [min_self])
  · change star (initial d p) = _
    simp [initial, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, apply_ite]

theorem initial_trace (d : ℕ) (p : ℝ) (hp : p ≤ 1) :
    (normalizedTrace (initial d p)).re = (⌊p*d⌋₊ : ℝ) / d := by
  have hd : ⌊p*d⌋₊ ≤ d := Nat.floor_le_of_le (by
    simpa using mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) d))
  have hc : (Finset.univ.filter (fun i : Fin d => i.val < ⌊p*d⌋₊)).card = ⌊p*d⌋₊ := by
    rcases hd.eq_or_lt with h | h
    · rw [h, Finset.filter_true_of_mem (by intro i _; exact i.isLt)]
      simp
    · let j : Fin d := ⟨_, h⟩
      rw [show (Finset.univ.filter (fun i : Fin d => i.val < ⌊p*d⌋₊)) = Finset.Iio j by
        ext i; simp [Fin.lt_def, j], Fin.card_Iio]
  simp only [normalizedTrace, initial, Matrix.trace_diagonal, Complex.div_natCast_re,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc, Complex.natCast_re]

abbrev dims (n : ℕ) := n+1
abbrev M := MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ)
def tr : M →ₗ[ℂ] ℂ := matrixUltratraceLinear dims (fun _ => Nat.succ_pos _) (hyperfilter ℕ)
def seqCut (p : ℝ) := boundedProjectionSequence dims (fun n => initial (dims n) p)
  (fun n => initial_proj (dims n) p)
def cut (p : ℝ) : M := matrixQuotientStarAlgHom dims (hyperfilter ℕ : Filter ℕ) (seqCut p)

theorem cut_proj (p : ℝ) : IsStarProjection (cut p) :=
  (boundedProjectionSequence_isProjection dims _ _).map
    (matrixQuotientStarAlgHom dims (hyperfilter ℕ : Filter ℕ))

theorem cut_mul (p q : ℝ) : cut p * cut q = cut (min p q) := by
  unfold cut
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  exact funext fun n => initial_mul (dims n) p q

theorem tr_one : tr 1 = 1 :=
  matrixUltratrace_one dims (fun _ => Nat.succ_pos _) _

theorem cut_trace (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : (tr (cut p)).re = p := by
  apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (matrixSequenceUltratrace_tendsto dims (fun _ => Nat.succ_pos _) (hyperfilter ℕ) (seqCut p)))
  change Tendsto (fun n => (normalizedTrace (initial (dims n) p)).re) _ _
  simp_rw [initial_trace _ p hp.2]
  apply Filter.Tendsto.mono_left _ Nat.hyperfilter_le_atTop
  exact (tendsto_nat_floor_mul_div_atTop hp.1).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))


/-- One colour uses the lower interval and the other the upper interval. -/
def oriented (b : Bool) (p : ℝ) : M := if b then cut p else 1 - cut (1-p)

theorem oriented_proj (b : Bool) (p : ℝ) : IsStarProjection (oriented b p) := by
  cases b
  · exact (cut_proj _).one_sub
  · exact cut_proj _

theorem oriented_trace (b : Bool) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (tr (oriented b p)).re = p := by
  have h : 1-p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  cases b
  · simp [oriented, tr_one, cut_trace _ h]
  · exact cut_trace _ hp

theorem oriented_mul (b : Bool) (p q : ℝ) :
    oriented b p * oriented b q = oriented b (min p q) := by
  cases b
  · simp only [oriented, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub,
      one_mul, mul_one, cut_mul]
    rcases le_total p q with h | h
    · rw [min_eq_left h, min_eq_right (sub_le_sub_left h 1)]
      abel
    · rw [min_eq_right h, min_eq_left (sub_le_sub_left h 1)]
      abel
  · exact cut_mul p q

theorem opposite_trace {b c : Bool} (h : b ≠ c) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (tr (oriented b p * oriented c q)).re = max 0 (p + q - 1) := by
  have h1 : 1-p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have h2 : 1-q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  have him (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      min x y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  cases b <;> cases c <;> try contradiction
  · simp only [oriented, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul, cut_mul,
      map_sub, Complex.sub_re, cut_trace _ hq, cut_trace _ (him _ _ h1 hq)]
    grind
  · simp only [oriented, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, cut_mul,
      map_sub, Complex.sub_re, cut_trace _ hp, cut_trace _ (him _ _ hp h2)]
    grind

end SynchronousBinary.Tsirelson.Weighted
