import SynchronousBinary.Tsirelson.SplitTrial
import SynchronousBinary.Tsirelson.RecoveryCycle
import SynchronousBinary.Tsirelson.WeightedGap

/-! §5.1. Passage to a single matrix limit. The remaining local estimate
concerns the choice of Pauli coordinates for the comparison tuple. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter TracialUltrapower
open scoped Topology ComplexOrder
open Weighted (MQ utrace)

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

def Witness (M : Matrix ι ι ℝ) (law : ι → ℕ → ℝ) (bound : ℝ) :=
  ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : ι → MQ d),
    (∀ i, IsSelfAdjoint (Y i)) ∧ (∀ i k, (utrace d hd (Y i ^ k)).re = law i k) ∧
    score (utrace d hd) M Y ≤ bound

theorem score_reindex {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    {κ : Type} [Fintype κ] (e : κ ≃ ι) (M : Matrix ι ι ℝ) (X : ι → A) :
    score τ (M.submatrix e e) (X ∘ e) = score τ M X :=
  restrict_score e.injective M X (by simp [e.surjective.range_eq])

theorem witness_iff {n : ℕ} (e : Fin n ≃ ι) (law : ι → ℕ → ℝ) (bound : ℝ) :
    Witness M law bound ↔ Weighted.Feasible
      (Weighted.quadratic (fun i j => M (e i) (e j))) (law ∘ e) bound := by
  constructor
  · rintro ⟨d,hd,Y,hy,hl,hc⟩
    refine ⟨d,hd,Y ∘ e,fun i => hy _,fun i => hl _,?_⟩
    exact (score_reindex (utrace d hd) e M Y).trans_le hc
  · rintro ⟨d,hd,Y,hy,hl,hc⟩
    refine ⟨d,hd,Y ∘ e.symm,fun i => hy _,?_,?_⟩
    · intro i k
      simpa using hl (e.symm i) k
    rw [← score_reindex (utrace d hd) e]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hc

theorem witness_closed {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (X : ι → A) (bound : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Witness M (fun i k => (τ (X i ^ k)).re) (bound+ε)) :
    Witness M (fun i k => (τ (X i ^ k)).re) bound := by
  let e := (Fintype.equivFin ι).symm
  let K := ‖X‖ + 1
  have hK : 0 < K := by unfold K; positivity
  let _ : Nontrivial A :=
    ⟨0,1,fun he => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ he).trans hu))⟩
  have hb (i) : ‖X i‖ ≤ K := (norm_le_pi_norm X i).trans (by unfold K; linarith)
  have hm (i) (r : ℕ) : (τ ((X (e i))^(r+r))).re ≤ K^(r+r) :=
    (Complex.re_le_norm _).trans ((norm_trace_le_traceTwoNorm τ hu _).trans
      ((traceTwoNorm_le τ hu _).trans ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb _) _))))
  rw [witness_iff e]
  by_contra hh
  obtain ⟨ε,hε,hn⟩ := Weighted.infeasible_gap _ _ _ K hK hm hh
  exact hn ((witness_iff e _ _).mp (h ε hε))

theorem tangent_lower {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hpos : ∀ a, 0 ≤ (τ (star a * a)).re)
    (hp : M.PosSemidef) {V Y : ι → A}
    (hv : ∀ i, IsSelfAdjoint (V i)) (hy : ∀ i, IsSelfAdjoint (Y i)) :
    score τ M Y + 2 * bil τ M (V - Y) Y ≤ score τ M V := by
  have h := score_pos hp hpos (X:=V-Y) (fun i => (hv i).sub (hy i))
  have hs := hp.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  have he := bil_swap ht M Y V
  rw [hs] at he
  simp only [score,bil,Pi.sub_apply,sub_mul,mul_sub,map_sub,Complex.sub_re,
    Finset.sum_sub_distrib] at he h ⊢
  linarith

variable [DecidableEq ι]

/-- A local hypothesis on the comparison variables, independent of transfer.
Here `b,c,f,g` are the Pauli coordinates of the rescaled increment and `Y`
consists of the two unperturbed diagonal blocks, with their original laws.
Only the mixed pairing of the diagonal error needs to tend to zero. -/
def CornerEstimate (M : Matrix ι ι ℝ) (s x y : ι → ℝ) : Prop :=
  ∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ X : ι ⊕ ι → A, (∀ i, IsSelfAdjoint (X i)) →
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Z : ι → MQ d),
      (∀ i, IsSelfAdjoint (Z i)) →
      (∀ i k, (utrace d hd (Z i ^ k)).re =
        (mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) k).re) →
      score (utrace d hd) M Z / t^2 ≤ R →
      ∃ (u : ℕ → ℕ) (hu : ∀ k, 0 < u k) (Y : ι ⊕ ι → MQ u) (b c f g : ι → MQ u),
        (∀ i, IsSelfAdjoint (Y i)) ∧
        (∀ i k, (utrace u hu (Y i ^ k)).re = (τ (X i ^ k)).re) ∧
        (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, IsSelfAdjoint (c i)) ∧
        (∀ i, IsSelfAdjoint (f i)) ∧ (∀ i, IsSelfAdjoint (g i)) ∧
        score (halfTrace (utrace u hu)) M (velocity x y b c f g) =
          score (utrace d hd) M Z / t^2 ∧
        |bil (utrace u hu) (S M s x y) (Sum.elim (b+c) (b-c) - Y) Y| ≤ ε

omit [DecidableEq ι] in
theorem quadratic_cstar (hm : QuadraticTransfer M) {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a)) :
    Transfer τ.toLinearMap M := by
  intro X hX
  obtain ⟨N,ν,π,hν,htr,hf,hno,_,hfin,hπ,_⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension τ ht
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := hm N ν (hν.trans hu) htr hf hno hfin
    (π ∘ X) (fun i => (hX i).map π)
  refine ⟨d,hd,Y,hY,?_,hc.trans (le_of_eq ?_)⟩
  · intro i r
    change _ = (τ (X i ^ r)).re
    rw [hl]
    change (ν (π (X i) ^ r)).re = _
    rw [← map_pow,hπ]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun z : ℂ => M i j * z.re) ((congrArg ν (map_mul π (X i) (X j)).symm).trans (hπ _))

set_option maxHeartbeats 1800000 in
theorem Frame.transfer_of_corner (h : Frame M s x y) (hc : CornerEstimate M s x y)
    (hm : QuadraticTransfer M) : QuadraticTransfer (S M s x y) := by
  intro K _ _ _ N τ hu ht _ _ _ X hX
  let B := CStarMatrix (Fin 2) (Fin 2) N.toStarSubalgebra
  let Φ : Half N.toStarSubalgebra ≃⋆ₐ[ℂ] B := CStarMatrix.ofMatrixStarAlgEquiv
  obtain ⟨ρ,U,hρ,htρ,hU,hlaw,hlim⟩ := h.upper_trial Φ τ hu ht X hX
  have hB := quadratic_cstar hm ρ hρ htρ
  let q := score τ.toLinearMap (S M s x y) X
  apply witness_closed (M:=S M s x y) τ hu X q
  intro ε he
  let r := q / 4 + ε / 8
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, score ρ.toLinearMap M (U t) / t^2 < r :=
    (hlim.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (show q / 4 < r from lt_add_of_pos_right _ (by positivity)))
  obtain ⟨t,hr,htl⟩ := (hsmall.and (hc τ hu ht X hX r (ε / 4) (by positivity))).exists
  obtain ⟨d,hd,Z,hZ,hl,hcost⟩ := hB (U t) (hU t)
  have hz : score (utrace d hd) M Z / t^2 ≤ r :=
    (div_le_div_of_nonneg_right hcost (sq_nonneg t)).trans hr.le
  have heq (i k) : (utrace d hd (Z i ^ k)).re =
      (mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) k).re :=
    (hl i k).trans (congrArg Complex.re (hlaw t i k))
  obtain ⟨u,hu',Y,b,c,f,g,hY,hlY,hb,hc',hf,hg,hs,herr⟩ := htl d hd Z hZ heq hz
  refine ⟨u,hu',Y,hY,hlY,?_⟩
  let σ := utrace u hu'
  have htr : ∀ a b, σ (a*b) = σ (b*a) := matrixUltratrace_mul_comm u hu' (hyperfilter ℕ)
  have hpos : ∀ a, 0 ≤ (σ (star a*a)).re := matrixUltratrace_gram_nonneg u hu' (hyperfilter ℕ)
  have hv : ∀ i, IsSelfAdjoint (Sum.elim (b+c) (b-c) i) := by
    rintro (i|i)
    · exact (hb i).add (hc' i)
    · exact (hb i).sub (hc' i)
  have hlo := (h.lower_velocity htr hpos b c f g hc' hf hg).trans (hs.le.trans hz)
  have htan := tangent_lower σ htr hpos h.S_psd hv hY
  have he' := (abs_le.mp herr).1
  unfold r at hlo
  unfold σ at htan hlo
  linarith only [hlo,htan,he']

theorem pentagon_of_corner (h : CornerEstimate Cycle.M 1 Cycle.x Cycle.y) :
    PentagonSplitting := Cycle.frame.transfer_of_corner h

theorem all_E_of_corner (hs : CornerEstimate Cycle.M 1 Cycle.x Cycle.y)
    (h : C) (n : ℕ) (hn : 0 < n) : E n :=
  all_E_of_cycle (pentagon_of_corner hs) h n hn

end SynchronousBinary.Tsirelson.Split
