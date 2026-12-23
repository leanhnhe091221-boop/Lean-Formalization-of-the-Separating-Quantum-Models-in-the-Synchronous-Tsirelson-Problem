import SynchronousBinary.Shared.Traces.TracialTraceHilbert
import SynchronousBinary.Shared.Analysis.FilterDiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/- Generalized from the corresponding MatrixTrace*, MatrixWOT*, MatrixFinite*,
   MatrixOperatorProduct, MatrixNormControlledRepresentatives and MatrixBoundedTraceBall
   proofs in this project, adapted from
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   revision 216c052eafb48cc89ef2c7d7061800b18962d72c (ThomGame/Analysis).
   Uses actual C-star bounded sequences and their proved trace-null quotient. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.TracialUltrapower
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)
variable [Nontrivial A]

theorem hilbertEmbedding_norm (x : TraceQuotient τ htr (U : Filter ι)) :
    ‖hilbertEmbedding τ htr hτ U x‖ = ‖traceSpaceEquiv τ htr hτ U x‖ :=
  UniformSpace.Completion.norm_coe _

theorem hilbertEmbedding_norm_tendsto (a : BoundedSequence ι A) :
    Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) (U : Filter ι)
      (𝓝 ‖hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a)‖) := by
  rw [hilbertEmbedding_norm]
  exact traceSpace_norm_tendsto τ htr hτ U a

theorem hilbertEmbedding_dist_tendsto (a bseq : BoundedSequence ι A) :
    Tendsto (fun i => ‖τ.toPreGNS (a.val i - bseq.val i)‖) (U : Filter ι)
      (𝓝 (dist (hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a))
        (hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) bseq)))) := by
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  exact hilbertEmbedding_norm_tendsto τ htr hτ U (a - bseq)

theorem hilbertEmbedding_norm_le (a : BoundedSequence ι A) (K : ℝ)
    (hA : ∀ i, ‖(a.val i)‖ ≤ K) :
    ‖hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a)‖ ≤ K := by
  apply le_of_tendsto (hilbertEmbedding_norm_tendsto τ htr hτ U a)
  apply Filter.Eventually.of_forall
  intro i
  exact (traceTwoNorm_le τ hτ _).trans (hA i)



open Filter
open scoped Topology


def boundedTraceBall (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)
    (K : ℝ) : Set (TraceHilbert τ htr hτ U) :=
  {x | ∃ a : BoundedSequence ι A, (∀ i, ‖(a.val i)‖ ≤ K) ∧
    hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a) = x}

theorem boundedTraceBall_norm_le 
    (U : Ultrafilter ι) (K : ℝ) {x : TraceHilbert τ htr hτ U}
    (hx : x ∈ boundedTraceBall τ htr hτ U K) : ‖x‖ ≤ K := by
  obtain ⟨a, hA, rfl⟩ := hx
  exact hilbertEmbedding_norm_le τ htr hτ U a K hA

section NatIndex
variable (U : Ultrafilter Nat)

theorem exists_matrixDiagonal_of_fast_approximation
    (hU : (U : Filter Nat) ≤ atTop) (K : ℝ) (hK : 0 ≤ K)
    (a : Nat → BoundedSequence ℕ A) (hA : ∀ k n, ‖((a k).val n)‖ ≤ K)
    (x : TraceHilbert τ htr hτ U)
    (hx : ∀ k, dist (hilbertEmbedding τ htr hτ U
      (quotientMk τ htr (U : Filter Nat) (a k))) x ≤ 1 / ((k : ℝ) + 1)) :
    ∃ bseq : BoundedSequence ℕ A, (∀ n, ∃ k, bseq.val n = (a k).val n) ∧
      hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter Nat) bseq) = x := by
  classical
  let r : Nat → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := by intro k; dsimp [r]; positivity
  have hranti : Antitone r := by
    intro k m hkm
    dsimp [r]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hkm 1
  let v := fun k => hilbertEmbedding τ htr hτ U
    (quotientMk τ htr (U : Filter Nat) (a k))
  have hpair : ∀ m k, k ≤ m → dist (v m) (v k) < 3 * r k := by
    intro m k hkm
    have ht := dist_triangle (v m) x (v k)
    rw [dist_comm x (v k)] at ht
    have hm := hx m
    have hk := hx k
    have ha := hranti hkm
    have hp := hr k
    change dist (v m) x ≤ r m at hm
    change dist (v k) x ≤ r k at hk
    linarith
  let P : Nat → Nat → Prop := fun m n =>
    ∀ k ∈ Finset.range (m + 1), ‖τ.toPreGNS ((a m).val n - (a k).val n)‖ ≤ 3 * r k
  have hP : ∀ m, ∀ᶠ n in (U : Filter Nat), P m n := by
    intro m
    apply (eventually_all_finset (Finset.range (m + 1))).2
    intro k hk
    have hkm : k ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    exact ((hilbertEmbedding_dist_tendsto τ htr hτ U (a m) (a k)).eventually
      (gt_mem_nhds (hpair m k hkm))).mono (fun _ h => h.le)
  let bseq : BoundedSequence ℕ A :=
    ⟨fun n => (a (diagonalDepth P n - 1)).val n, K, hK, fun n => hA _ n⟩
  let y := hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter Nat) bseq)
  have hy : ∀ k, dist y (v k) ≤ 3 * r k := by
    intro k
    apply le_of_tendsto (hilbertEmbedding_dist_tendsto τ htr hτ U bseq (a k))
    filter_upwards [diagonalDepth_pred_eventually P (U : Filter Nat) hU hP k] with n hn
    exact hn.2 k (Finset.mem_range.mpr (by omega))
  have hxy : y = x := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hz : Tendsto (fun k => 4 * r k) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hz
    intro k
    have ht := dist_triangle y (v k) x
    have hb := hy k
    have hk := hx k
    change dist (v k) x ≤ r k at hk
    linarith
  exact ⟨bseq, fun n => ⟨diagonalDepth P n - 1, rfl⟩, hxy⟩

theorem boundedTraceBall_mem_of_fast_approximation
    (hU : (U : Filter Nat) ≤ atTop) (K : ℝ) (hK : 0 ≤ K)
    (a : Nat → BoundedSequence ℕ A) (hA : ∀ k n, ‖((a k).val n)‖ ≤ K)
    (x : TraceHilbert τ htr hτ U)
    (hx : ∀ k, dist (hilbertEmbedding τ htr hτ U
      (quotientMk τ htr (U : Filter Nat) (a k))) x ≤ 1 / ((k : ℝ) + 1)) :
    x ∈ boundedTraceBall τ htr hτ U K := by
  obtain ⟨bseq, hB, hBx⟩ := exists_matrixDiagonal_of_fast_approximation τ htr hτ U hU K hK a hA x hx
  refine ⟨bseq, ?_, hBx⟩
  intro n
  obtain ⟨k, hk⟩ := hB n
  rw [hk]
  exact hA k n

theorem boundedTraceBall_isClosed (hU : (U : Filter Nat) ≤ atTop)
    (K : ℝ) (hK : 0 ≤ K) : IsClosed (boundedTraceBall τ htr hτ U K) := by
  classical
  apply IsSeqClosed.isClosed
  intro v x hv hx
  have hchoose : ∀ k : Nat, ∃ n : Nat, dist (v n) x < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hx (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨n, hn n le_rfl⟩
  choose s hs using hchoose
  have ha : ∀ k, ∃ a : BoundedSequence ℕ A,
      (∀ n, ‖(a.val n)‖ ≤ K) ∧
      hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter Nat) a) = v (s k) :=
    fun k => hv (s k)
  choose a hA hAv using ha
  apply boundedTraceBall_mem_of_fast_approximation τ htr hτ U hU K hK a hA x
  intro k
  rw [hAv k]
  exact (hs k).le

theorem boundedTraceBall_isComplete (hU : (U : Filter Nat) ≤ atTop)
    (K : ℝ) (hK : 0 ≤ K) : IsComplete (boundedTraceBall τ htr hτ U K) :=
  (boundedTraceBall_isClosed τ htr hτ U hU K hK).isComplete


end NatIndex


open Filter

end SynchronousBinary.TracialUltrapower
