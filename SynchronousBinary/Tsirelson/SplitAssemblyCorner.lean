import SynchronousBinary.Tsirelson.SplitAssemblyEstimate

/-! It suffices to align the comparison variables for finite atom laws.
The final passage to arbitrary compactly supported marginal laws is by
the finite test theorem of §4.1. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter TracialUltrapower
open Weighted (MQ utrace Atoms)
open scoped Topology ComplexOrder
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

/-- For each fixed finite test, all sufficiently small perturbations
share the same uniform second-moment bound for the conjugation errors. -/
def AtomicAlignment (M : Matrix ι ι ℝ) (s x y : ι → ℝ) : Prop :=
  ∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ (P : ι ⊕ ι → Atoms A) (R : ℝ),
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Z : ι → MQ d),
      (∀ i, IsSelfAdjoint (Z i)) →
      (∀ i k, (utrace d hd (Z i ^ k)).re =
        (mixture τ.toLinearMap (s i) t (P (.inl i)).eval (P (.inr i)).eval k).re) →
      score (utrace d hd) M Z / t^2 ≤ R →
      ∃ (u : ℕ → ℕ) (hu : ∀ k, 0 < u k) (Y : ι ⊕ ι → MQ u) (W r : ι → Half (MQ u)),
        (∀ i, IsSelfAdjoint (Y i)) ∧
        (∀ i k, (utrace u hu (Y i ^ k)).re = (τ ((P i).eval ^ k)).re) ∧
        (∀ i, IsSelfAdjoint (W i)) ∧
        score (halfTrace (utrace u hu)) M W = score (utrace d hd) M Z ∧
        Aligned s x y t K u hu Y W r

/-- Extension of any family of quadratic score comparisons on atom tests. -/
theorem transfer_from_atoms {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hu : τ 1 = 1)
    (h : ∀ p : ι → Atoms N.toStarSubalgebra, Witness M
      (fun i k => (τ ((p i).eval^k)).re) (score τ.toLinearMap M (fun i => (p i).eval))) :
    Transfer τ.toLinearMap M := by
  let e := (Fintype.equivFin ι).symm
  let w := Weighted.quadratic (fun i j => M (e i) (e j))
  have hobj : Weighted.ObjectiveTransfer N τ w := by
    apply (Weighted.atoms_tests_iff N τ hu w).mpr
    intro p
    let P := p ∘ e.symm
    have he : (fun i => (P i).eval) ∘ e = fun i => (p i).eval := by
      funext i
      simp only [P,Function.comp_apply,e.symm_apply_apply]
    have hs : Weighted.value τ.toLinearMap w (fun i => (p i).eval) =
        score τ.toLinearMap M (fun i => (P i).eval) := by
      rw [← he]
      exact score_reindex _ e M _
    rw [hs]
    have hw := (witness_iff e _ _).mp (h P)
    simpa only [Function.comp_def,P,e.symm_apply_apply] using hw
  intro X hX
  change Witness M (fun i k => (τ (X i ^ k)).re) (score τ.toLinearMap M X)
  apply (witness_iff e _ _).mpr
  rw [← score_reindex τ.toLinearMap e M X]
  exact hobj (X ∘ e) (fun i => hX _)

variable [DecidableEq ι]

theorem Frame.aligned_bound (h : Frame M s x y)
    {u : ℕ → ℕ} {hu : ∀ k, 0 < u k}
    {Y : ι ⊕ ι → MQ u} {W r : ι → Half (MQ u)}
    {t K R ε : ℝ} (hp : 0 < t)
    (hY : ∀ i, IsSelfAdjoint (Y i)) (hW : ∀ i, IsSelfAdjoint (W i))
    (ha : Aligned s x y t K u hu Y W r)
    (hscore : score (halfTrace (utrace u hu)) M W / t^2 ≤ R)
    (hsmall : (∑ i, ∑ j, |S M s x y i j|) * (t*(4*K)) ≤ ε) :
    score (utrace u hu) (S M s x y) Y ≤ 4*R + 2*ε := by
  choose b c f g hb hc hf hg he using
    fun i => coordinates (h.unit i) hp.ne' (s i) (W i) (hW i)
  let σ := utrace u hu
  have htr : ∀ a b, σ (a*b) = σ (b*a) := matrixUltratrace_mul_comm u hu (hyperfilter ℕ)
  have hpos : ∀ a, 0 ≤ (σ (star a*a)).re := matrixUltratrace_gram_nonneg u hu (hyperfilter ℕ)
  have hv : ∀ i, IsSelfAdjoint (Sum.elim (b+c) (b-c) i) := by
    rintro (i|i)
    · exact (hb i).add (hc i)
    · exact (hb i).sub (hc i)
  have hs := divided_score h (halfTrace σ) (half_cyclic _ htr)
    W (velocity x y b c f g) hp he
  have hlo := (h.lower_velocity htr hpos b c f g hc hf hg).trans (hs.le.trans hscore)
  have htan := tangent_lower σ htr hpos h.S_psd hv hY
  have herr := (bil_abs_bound _ (h.diagonal_error hp hY ha b c f g he)).trans hsmall
  have he' := (abs_le.mp herr).1
  unfold σ at htan hlo
  linarith only [hlo,htan,he']

theorem Frame.transfer_of_atomic_alignment (h : Frame M s x y)
    (ha : AtomicAlignment M s x y) (hm : QuadraticTransfer M) :
    QuadraticTransfer (S M s x y) := by
  intro K _ _ _ N τ hu ht _ _ _
  apply transfer_from_atoms N τ hu
  intro P
  let X := fun i => (P i).eval
  have hX (i) : IsSelfAdjoint (X i) := by
    unfold X
    rw [← Weighted.Atoms.staircase]
    exact (P i).toStair.X_sa
  let B := CStarMatrix (Fin 2) (Fin 2) N.toStarSubalgebra
  let Φ : Half N.toStarSubalgebra ≃⋆ₐ[ℂ] B := CStarMatrix.ofMatrixStarAlgEquiv
  obtain ⟨ρ,U,hρ,htρ,hU,hlaw,hlim⟩ := h.upper_trial Φ τ hu ht X hX
  have hB := quadratic_cstar hm ρ hρ htρ
  let q := score τ.toLinearMap (S M s x y) X
  apply witness_closed (M:=S M s x y) τ hu X q
  intro ε he
  let R := q / 4 + ε / 8
  obtain ⟨L,_,hall⟩ := ha τ hu ht P R
  let C := ∑ i, ∑ j, |S M s x y i j|
  have hdecay : Tendsto (fun t : ℝ => C * (t*(4*L))) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (hh.mul_const (4*L)).const_mul C
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, score ρ.toLinearMap M (U t) / t^2 < R :=
    (hlim.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (show q / 4 < R from lt_add_of_pos_right _ (by positivity)))
  obtain ⟨t,hr,htl,hsmall',hp⟩ := (hsmall.and (hall.and
    ((hdecay.eventually (gt_mem_nhds (by positivity : 0 < ε/4))).and self_mem_nhdsWithin))).exists
  obtain ⟨d,hd,Z,hZ,hl,hcost⟩ := hB (U t) (hU t)
  have hz : score (utrace d hd) M Z / t^2 ≤ R :=
    (div_le_div_of_nonneg_right hcost (sq_nonneg t)).trans hr.le
  have heq (i k) : (utrace d hd (Z i ^ k)).re =
      (mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) k).re :=
    (hl i k).trans (congrArg Complex.re (hlaw t i k))
  obtain ⟨u,hu',Y,W,r,hY,hlY,hW,hs,ha'⟩ := htl d hd Z hZ heq hz
  refine ⟨u,hu',Y,hY,hlY,?_⟩
  have hw : score (halfTrace (utrace u hu')) M W / t^2 ≤ R := by rw [hs]; exact hz
  have hb := h.aligned_bound (show 0 < t from hp) hY hW ha' hw hsmall'.le
  exact hb.trans (by unfold R; linarith)

end SynchronousBinary.Tsirelson.Split
