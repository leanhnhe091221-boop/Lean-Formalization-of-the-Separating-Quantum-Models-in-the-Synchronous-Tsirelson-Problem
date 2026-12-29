import SynchronousBinary.Tsirelson.WeightedHornBins
import SynchronousBinary.MatrixProjectionRankTrace

/-! §18.1. Reduction to the finite list statement of Horn's theorem.
The premise concerns actual eigenvalues of two finite Hermitian matrices
and their sum, with multiplicities. Neither bounds on the representatives
nor any approximation or ultraproduct conclusion are part of that premise. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter VonNeumannProjection
open scoped ComplexOrder CStarAlgebra Topology Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Horn

/-- The spectral list may be permuted, but multiplicities must agree. -/
def Listed {n : ℕ} (A : CMatrix n) (q : ℝ → ℝ) : Prop :=
  ∃ (hA : IsSelfAdjoint A) (p : Equiv.Perm (Fin n)),
    ∀ i, hA.isHermitian.eigenvalues i = average q n (p i).val

def EqualBins (q r s : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ U V : CMatrix n, Listed U q ∧ Listed V r ∧ Listed (U+V) s

variable {n : ℕ} {q : ℝ → ℝ} {B : CMatrix n}

theorem Listed.bound (h : Listed B q) (hn : 0 < n) {K : ℝ}
    (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) :
    matrixOpNorm B ≤ K := by
  obtain ⟨hB,p,hp⟩ := h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ B) : |t| ≤ K := by
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i,rfl⟩ := ht
    rw [hp]
    exact average_bound hq hb hn _
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hB with h|h
  · simpa only [matrixOpNorm,abs_norm] using hspec _ h
  · simpa only [matrixOpNorm,abs_neg,abs_norm] using hspec _ h

theorem Listed.trace (h : Listed B q) (k : ℕ) :
    (normalizedTrace (B^k)).re = (∑ i : Fin n, (average q n i.val)^k) / (n:ℝ) := by
  obtain ⟨hB,p,hp⟩ := h
  rw [← cfc_pow_id (R := ℝ) B k hB, matrix_cfc_trace hB.isHermitian]
  simp only [hp]
  rw [Equiv.sum_comp p (fun i : Fin n => (average q n i.val)^k)]

theorem limit_sa {U : BoundedMatrixSequence dims}
    (h : ∀ m, Listed (U.val m) q) : IsSelfAdjoint (quot dims U) := by
  have hu : IsSelfAdjoint U :=
    Subtype.ext (funext fun m => (h m).choose.star_eq)
  exact hu.map (matrixQuotientStarAlgHom dims (hyperfilter ℕ : Filter ℕ))

theorem limit_trace {U : BoundedMatrixSequence dims} {K : ℝ}
    (h : ∀ m, Listed (U.val m) q) (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (k : ℕ) :
    (tr ((quot dims U)^k)).re = ∫ t in (0:ℝ)..1, (q t)^k := by
  apply tendsto_nhds_unique (powers_tendsto dims (fun _ => Nat.succ_pos _) U k)
  apply Filter.Tendsto.mono_left _ Nat.hyperfilter_le_atTop
  exact (tendsto_averages hq hb k).congr (fun m => ((h m).trace k).symm)

/-- The three lists produce a single pair in one tracial matrix quotient. -/
theorem limit {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (X Y : A) {q r s : ℝ → ℝ}
    (hq : increasingLaw τ X q) (hr : increasingLaw τ Y r) (hs : increasingLaw τ (X+Y) s)
    (h : EqualBins q r s) :
    ∃ u v : M, IsSelfAdjoint u ∧ IsSelfAdjoint v ∧
      (∀ k : ℕ, (tr (u^k)).re = (τ (X^k)).re) ∧
      (∀ k : ℕ, (tr (v^k)).re = (τ (Y^k)).re) ∧
      (∀ k : ℕ, (tr ((u+v)^k)).re = (τ ((X+Y)^k)).re) := by
  choose U V hu hv hw using fun m : ℕ => h (dims m) (Nat.succ_pos m)
  let B : BoundedMatrixSequence dims :=
    ⟨U, ‖X‖, norm_nonneg _, fun m => (hu m).bound (Nat.succ_pos m) hq.1 hq.2.1⟩
  let D : BoundedMatrixSequence dims :=
    ⟨V, ‖Y‖, norm_nonneg _, fun m => (hv m).bound (Nat.succ_pos m) hr.1 hr.2.1⟩
  refine ⟨quot dims B, quot dims D, limit_sa hu, limit_sa hv,
    fun k => (limit_trace hu hq.1 hq.2.1 k).trans (hq.2.2 k),
    fun k => (limit_trace hv hr.1 hr.2.1 k).trans (hr.2.2 k), ?_⟩
  intro k
  rw [← map_add]
  exact (limit_trace (U := B+D) hw hs.1 hs.2.1 k).trans (hs.2.2 k)

end Horn

open Horn

/-- The external equal-bin eigenvalue assertion, only for the two
finite-spectrum inputs needed here. The sum can have infinite spectrum. -/
def HornLists : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x) = 0 → x = 0) →
    NormalOnPositive N τ → (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ (x y : Stair N.toStarSubalgebra) (q r s : ℝ → ℝ),
    increasingLaw τ x.X q → increasingLaw τ y.X r → increasingLaw τ (x.X+y.X) s →
    EqualBins q r s

theorem horn_pair_of_lists (h : HornLists) : HornPair := by
  intro H _ _ _ N τ h₁ ht hf hno hfin x y
  obtain ⟨q,hq⟩ := exists_law τ h₁ x.X x.X_sa
  obtain ⟨r,hr⟩ := exists_law τ h₁ y.X y.X_sa
  obtain ⟨s,hs⟩ := exists_law τ h₁ _ (x.X_sa.add y.X_sa)
  exact ⟨dims,fun _ => Nat.succ_pos _,
    limit τ x.X y.X hq hr hs (h N τ h₁ ht hf hno hfin x y q r s hq hr hs)⟩

theorem triangle_of_lists (h : HornLists) : CycleTransfer (fun _ : Fin 3 => 1) :=
  triangle_of_horn (horn_pair_of_lists h)

end SynchronousBinary.Tsirelson.Weighted
