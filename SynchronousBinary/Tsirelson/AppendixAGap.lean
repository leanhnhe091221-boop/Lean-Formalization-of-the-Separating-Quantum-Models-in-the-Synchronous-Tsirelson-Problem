import SynchronousBinary.Tsirelson.AppendixAChart
import SynchronousBinary.Tsirelson.AppendixALabels
import SynchronousBinary.Tsirelson.GapIndependentJacobian
import SynchronousBinary.Tsirelson.RigidBranch

/-! Lemma A.1 in gap coordinates. In all sufficiently large odd dimensions
and for every analytic labeling at generic parameters, every choice of
eight gaps has full differential rank. We also keep the inverse chart
for applying arithmetic specialization at arbitrary nearby parameters. -/
noncomputable section
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology SynchronousBinary.Tsirelson.Word
variable {n : ℕ} {x : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n}

def FullRank (r : GapVector → Rigid.Site n → ℝ) (x : GapVector) : Prop :=
  Separated (r x) ∧ ∀ f : Option (Fin 8) → Rigid.Site n, Function.Injective f →
    AlgebraicIndependent ℚ (selected r f x) ∧
    Function.Injective (fderiv ℝ (selected r f) x)

/-- Lemma A.1, for arbitrary physical root labels. -/
theorem eventual_gap_rank :
    ∀ᶠ n : ℕ in atTop, ∀ x : GapVector, AlgebraicIndependent ℚ x → AdmissibleAt n x →
      ∀ r : GapVector → Rigid.Site n → ℝ, DifferentiableAt ℝ r x →
        Function.Injective (r x) → (∀ᶠ y in 𝓝 x, RootList n y (r y)) → FullRank r x := by
  filter_upwards [eventual_labeled_independence] with n hn
  intro x hx had r hr hi he
  obtain ⟨hs,ha⟩ := hn x hx had (r x) he.self_of_nhds hi
  exact ⟨hs,fun f hf => ⟨ha f hf,
    independent_gap_jacobian (d := 2*n+1) (by omega) hx hr he f (ha f hf)⟩⟩

theorem FullRank.determinant (h : FullRank r x) (hf : Function.Injective f) :
    (LinearMap.toMatrix' (fderiv ℝ (selected r f) x).toLinearMap).det ≠ 0 := by
  have h₁ := (h.2 f hf).2
  have h₂ : Function.Injective (LinearMap.toMatrix'
      (fderiv ℝ (selected r f) x).toLinearMap).mulVec := by
    intro u v e
    apply h₁
    simpa using e
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h₂)).ne_zero

def HasChartAt (r : GapVector → Rigid.Site n → ℝ) (f : Option (Fin 8) → Rigid.Site n)
    (x : GapVector) : Prop :=
  AlgebraicIndependent ℚ x ∧ FullRank r x ∧
  ∀ M R : GapVector → GapArray, (∀ᶠ y in 𝓝 x, ContinuousAt M y) →
    (∀ᶠ y in 𝓝 x, ContinuousAt R y) →
    signedGaps (limitingCoefficients (selected r f x) (M x)) →
    Nonempty (InverseChart r f M R x)

theorem eventual_chart_at :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in 𝓝 Rigid.center, AlgebraicIndependent ℚ x →
      ∀ r : GapVector → Rigid.Site n → ℝ, AnalyticAt ℝ r x → Function.Injective (r x) →
        (∀ᶠ y in 𝓝 x, RootList n y (r y)) →
        ∀ f : Option (Fin 8) → Rigid.Site n, Function.Injective f →
          StrictLeast (r x) (f none) → HasChartAt r f x := by
  filter_upwards [eventual_gap_rank] with n hn
  filter_upwards [admissible_near n Rigid.center_weights] with x ha
  intro hx r hr hi he f hf ho
  have hs := hn x hx (ha hx).self_of_nhds r hr.differentiableAt hi he
  have hg : ∀ᶠ y in 𝓝 x, GoodRootData n y (r y) :=
    (ha hx).and ((separated_near hr.continuousAt hs.1).and he)
  exact ⟨hx,hs,fun _ _ hM hR hS => inverse_chart hr hg hf ho (hs.2 f hf).2 hM hR hS⟩

theorem diagonal_parameters (F : Rigid.WeightFamily n) :
    Tendsto (fun k => Rigid.diagPoint (F.weights k)) atTop (𝓝 Rigid.center) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact ((tendsto_pi_nhds.mp F.equal_limit 0).congr'
      (Eventually.of_forall fun k => (F.match_params k).v.symm))
  · exact ((tendsto_pi_nhds.mp F.equal_limit 1).congr'
      (Eventually.of_forall fun k => (F.match_params k).w.symm))
  · exact ((tendsto_pi_nhds.mp F.equal_limit 2).congr'
      (Eventually.of_forall fun k => (F.match_params k).z.symm))
  all_goals exact tendsto_const_nhds

/-- Generic chart points are dense in a neighborhood of the diagonal
field along any fixed admissible weight sequence approaching equality. -/
theorem eventual_diagonal_charts :
    ∀ᶠ n : ℕ in atTop, ∀ F : Rigid.WeightFamily n, ∀ᶠ k : ℕ in atTop,
      ∃ r : GapVector → Rigid.Site n → ℝ,
        AnalyticAt ℝ r (Rigid.diagPoint (F.weights k)) ∧
        r (Rigid.diagPoint (F.weights k)) = Rigid.diagRoots (F.weights k) ∧
        ∀ᶠ a in 𝓝 (Rigid.diagPoint (F.weights k)), ∃ᶠ x in 𝓝 a,
          ∀ f : Option (Fin 8) → Rigid.Site n, Function.Injective f →
            f none = 0 → HasChartAt r f x := by
  filter_upwards [eventual_chart_at] with n hn
  intro F
  filter_upwards [(diagonal_parameters F).eventually hn.eventually_nhds] with k hk
  obtain ⟨r,hr,he,ho,hp⟩ := (F.good k).diag_branch
  have hi : Function.Injective (r (Rigid.diagPoint (F.weights k))) := by
    rw [he]; exact (F.weights k).diag_inj (F.good k).small.le
  refine ⟨r,hr,he,?_⟩
  have hu := hk.and <| hr.eventually_analyticAt.and <|
    (injective_near hr.continuousAt hi).and <| ho.and hp.eventually_nhds
  filter_upwards [hu.eventually_nhds] with a ha
  have hf : ∃ᶠ x in 𝓝 a, AlgebraicIndependent ℚ x :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 8 a)
  apply (hf.and_eventually ha).mono
  rintro x ⟨hx,hg,hr',hi',ho',hp'⟩ f hfi hfo
  exact hg hx r hr' hi' hp' f hfi (hfo.symm ▸ ho')

end SynchronousBinary.Tsirelson.AppendixA
