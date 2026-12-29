import SynchronousBinary.Tsirelson.AppendixASigned
import SynchronousBinary.Tsirelson.RigidLocalFive

/-! Signed inverse charts for a given continuous choice of physical
labels, in particular for the branches used to compute the first variation. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology SynchronousBinary.Tsirelson.Word
open Threshold.Physical (Legal)

theorem signed_for_roots :
    ∀ᶠ n : ℕ in atTop, ∀ p : Rigid.Weights n, Rigid.GoodWeights p →
      (∀ᶠ y in 𝓝 (Rigid.diagPoint p), AdmissibleAt n y) →
      ∀ r : GapVector → Rigid.Site n → ℝ,
        AnalyticAt ℝ r (Rigid.diagPoint p) → r (Rigid.diagPoint p) = Rigid.diagRoots p →
        (∀ᶠ y in 𝓝 (Rigid.diagPoint p), RootList n y (r y)) →
        ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j)
          (M R : GapVector → GapArray),
          (∀ᶠ y in 𝓝 (Rigid.diagPoint p), ContinuousAt M y ∧ ContinuousAt R y) →
          (∀ i, M (Rigid.diagPoint p) i i = Rigid.diagonalM p j i) →
          ∀ᶠ a in 𝓝 (Rigid.diagPoint p), ∃ᶠ x in 𝓝 a,
            AlgebraicIndependent ℚ x ∧ FullRank r x ∧
            Nonempty (InverseChart r (Rigid.labels hj) M R x) := by
  filter_upwards [eventual_gap_rank] with n hn
  intro p hp had r hr he hroot j hj M R hMR hm
  have hs := signed_near_diagonal hp hj hr.continuousAt he hMR.self_of_nhds.1 hm
  have hi : Function.Injective (r (Rigid.diagPoint p)) := by
    rw [he]; exact p.diag_inj hp.small.le
  have ho : StrictLeast (r (Rigid.diagPoint p)) (Rigid.labels hj none) := by
    rw [he]; exact hp.strict_least
  have hu := hr.eventually_analyticAt.and <| (injective_near hr.continuousAt hi).and <|
    (least_near hr.continuousAt ho).and <| hs.and <|
    (had.and (hroot.and hMR)).eventually_nhds
  filter_upwards [hu.eventually_nhds] with a ha
  have hf : ∃ᶠ x in 𝓝 a, AlgebraicIndependent ℚ x :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 8 a)
  apply (hf.and_eventually ha).mono
  rintro x ⟨hx,hr',hi',ho',hs',hu'⟩
  have h := hn x hx hu'.self_of_nhds.1 r hr'.differentiableAt hi' (hu'.mono fun _ h => h.2.1)
  have hg : ∀ᶠ y in 𝓝 x, GoodRootData n y (r y) := by
    filter_upwards [hu',separated_near hr'.continuousAt h.1] with y hy hs
    exact ⟨hy.1,hs,hy.2.1⟩
  exact ⟨hx,h,inverse_chart hr' hg (Rigid.labels_injective hj) ho'
    (h.2 _ (Rigid.labels_injective hj)).2 (hu'.mono fun _ h => h.2.2.1)
    (hu'.mono fun _ h => h.2.2.2) hs'⟩

theorem eventual_signed_for_roots :
    ∀ᶠ n : ℕ in atTop, ∀ F : Rigid.WeightFamily n, ∀ᶠ k : ℕ in atTop,
      let p := F.weights k
      ∀ r : GapVector → Rigid.Site n → ℝ,
        AnalyticAt ℝ r (Rigid.diagPoint p) → r (Rigid.diagPoint p) = Rigid.diagRoots p →
        (∀ᶠ y in 𝓝 (Rigid.diagPoint p), RootList n y (r y)) →
        ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j)
          (M R : GapVector → GapArray),
          (∀ᶠ y in 𝓝 (Rigid.diagPoint p), ContinuousAt M y ∧ ContinuousAt R y) →
          (∀ i, M (Rigid.diagPoint p) i i = Rigid.diagonalM p j i) →
          ∀ᶠ a in 𝓝 (Rigid.diagPoint p), ∃ᶠ x in 𝓝 a,
            AlgebraicIndependent ℚ x ∧ FullRank r x ∧
            Nonempty (InverseChart r (Rigid.labels hj) M R x) := by
  filter_upwards [signed_for_roots] with n hn
  intro F
  filter_upwards [F.admissible_diag] with k hk
  exact hn _ (F.good k) hk

end SynchronousBinary.Tsirelson.AppendixA
