import SynchronousBinary.DiffuseProjectionTraceRange
import SynchronousBinary.Tsirelson.ThresholdCentered
import SynchronousBinary.Tsirelson.RestrictedClass
import SynchronousBinary.TraceFiniteness

/-! The factor version needs only two tracial products of matrix amplifications. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Restricted VonNeumannFactor
open scoped ComplexOrder

namespace Factor
open Filter
open scoped Topology
variable (X : Space.{0})

def family (k : ℕ) := double X (Nat.succ_pos k)
abbrev target := product (family X) ultra

lemma target_factor (hf : IsFactor X.M) : IsFactor (target X).M :=
  amplification_product_factor X hf (fun k => (k+1)+(k+1))
    (fun k => Nat.add_pos_left (Nat.succ_pos k) _) ultra ultra_top

lemma target_class : InClass X (target X) :=
  InClass.ultraproduct (fun k =>
    InClass.amplifications X ((k+1)+(k+1)) (Nat.add_pos_left (Nat.succ_pos k) _)) ultra ultra_top

lemma target_maps : Maps X (target X) :=
  Maps.trans (Y := product (fun _ => X) ultra)
    ⟨(mk _ ultra).comp (constant X), constant_trace X _⟩
    (maps_product (fun k => Maps.into_amp X ((k+1)+(k+1))
      (Nat.add_pos_left (Nat.succ_pos k) _)) ultra ultra_top)

def sectionCut (p : ℝ) := projSeq (family X) (fun k => D X (Nat.succ_pos k) p)
  (fun k => D_proj X (Nat.succ_pos k) p)
def cut (p : ℝ) := mk (family X) ultra (sectionCut X p)
lemma cut_proj (p : ℝ) : IsStarProjection (cut X p) :=
  (seq_proj _ _ _).map _
lemma cut_mul (p q : ℝ) : cut X p * cut X q = cut X (min p q) := by
  unfold cut
  rw [← map_mul]
  exact congrArg (mk (family X) ultra) (Restricted.ext _ _ _ fun k =>
    D_mul X (Nat.succ_pos k) p q)

lemma cut_trace (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ((target X).tr (cut X p)).re = p := by
  apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (trace_tendsto (family X) ultra (sectionCut X p)))
  change Tendsto (fun k => ((double X (Nat.succ_pos k)).tr
    (D X (Nat.succ_pos k) p)).re) _ _
  simp_rw [D_trace _ _ _ hp.2]
  apply Tendsto.mono_left _ ultra_top
  exact (tendsto_nat_floor_mul_div_atTop hp.1).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

lemma centered_stair {n L : ℕ} (hL : 0 < L)
    (p : Fin n → ℝ) (a : ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : 2 * (|a| + ∑ i, w i) ≤ L) :
    Centered (target X) L (stairSum a w (fun i => cut X (p i))) := by
  let S := stairSum a w (fun i => sectionCut X (p i))
  have he : stairSum a w (fun i => cut X (p i)) = mk (family X) ultra S := by
    simp only [S, stairSum, cut, map_sum, map_smul, map_add, map_one]
  rw [he]
  refine centered_product _ _ ?_
  intro k
  have h : S k = place X (Nat.succ_pos k) (doubledDiag (cell p a w)) := by
    change eval (family X) k S = _
    simp only [S, stairSum, map_sum, map_smul, map_add, map_one]
    exact cell_sum X (Nat.succ_pos k) _ _ _
  rw [h]
  exact scalar_filler X (Nat.succ_pos k) _ _ (cell_bound p a w hw) L hL hb

def state : State X.Alg where
  val := X.tr.toLinearMap
  one := X.one
  cyclic := X.cyc
  positive a := (X.tr.map_nonneg (star_mul_self_nonneg a)).1

theorem centered_image (hf : IsFactor X.M)
    (φ : X.Alg →⋆ₐ[ℂ] (target X).Alg) (ht : ∀ a, (target X).tr (φ a) = X.tr a)
    (s : Stair X.Alg) (L : ℕ) (hL : 0 < L) (hb : 2 * (|s.base| + ∑ i, s.jump i) ≤ L) :
    Centered (target X) L (φ s.X) := by
  let p := s.mass (state X)
  let A := fun i => φ (s.P i)
  let B := fun i => cut X (p i)
  have hB (i) : IsStarProjection (B i) := cut_proj _ _
  have hn (i j : Fin s.n) (hij : i ≤ j) : B i * B j = B j := by
    unfold B
    rw [cut_mul, min_eq_right (s.mass_anti (state X) hij)]
  have he (i) : (target X).tr (A i) = (target X).tr (B i) := by
    rw [VonNeumannProjection.projection_trace_eq_real _ _ _ (hB i)]
    unfold A B
    rw [ht, cut_trace _ _ (s.mass_mem _ _)]
    exact VonNeumannProjection.projection_trace_eq_real _ _ _ (s.proj i)
  obtain ⟨U, hU⟩ := align_stair (target X) (target_factor X hf) (faithful _ _)
    s.base s.jump s.nonneg A B (fun i => (s.proj i).map φ) hB
    (fun i j hij => by unfold A; rw [← map_mul, s.nested _ _ hij]) hn he
  have hx := (centered_stair X hL p _ _ s.nonneg hb).conjugate U
  rw [hU] at hx
  simpa only [Stair.X, stairSum, A, map_add, map_smul, map_one, map_sum] using hx

theorem factor_fills (hf : IsFactor X.M) {a : X.Alg} (ha : IsSelfAdjoint a)
    {R : ℝ} (hb : ‖a‖ ≤ R) (L : ℕ) (hL : 0 < L) (hR : 6 * R ≤ L) :
    ∃ (Y : Space.{0}) (φ : X.Alg →⋆ₐ[ℂ] Y.Alg),
      InClass X Y ∧ IsFactor Y.M ∧ (∀ y, Y.tr (star y * y) = 0 → y = 0) ∧
      VonNeumannProjection.NormalOnPositive Y.M Y.tr ∧
      (∀ x, Y.tr (φ x) = X.tr x) ∧ Centered Y L (φ a) := by
  obtain ⟨φ, ht⟩ := target_maps X
  choose s _ _ _ he hm using fun n => stair_mesh X.M ha hb n
  have h (n) : Centered (target X) L (φ (s n).X) :=
    centered_image X hf φ ht (s n) L hL ((mul_le_mul_of_nonneg_left (hm n)
      (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  have hs : Tendsto (fun n => (s n).X) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) he ?_
    have h₀ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero] using h₀.const_mul (2*R)
  let Z := fun _ : ℕ => target X
  let ψ := (mk Z ultra).comp ((constant (target X)).comp φ)
  refine ⟨product Z ultra, ψ, InClass.ultraproduct (fun _ => target_class X) _ ultra_top,
    product_factor Z _ ultra_top (fun _ => target_factor X hf), faithful Z ultra, normal Z ultra,
    fun x => (constant_trace (target X) _ _).trans (ht x), ?_⟩
  exact centered_limit (target X) h ((map_continuous φ).continuousAt.tendsto.comp hs)

end Factor
end SynchronousBinary.Tsirelson.Threshold
