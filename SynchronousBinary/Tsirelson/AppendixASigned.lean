import SynchronousBinary.Tsirelson.AppendixAGap

/-! Produce the signed charts used in Proposition 9.2. At the diagonal
field only the diagonal entries of M are required. Relative to the
physical positions these are exactly the partial sums in (9.10). -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology SynchronousBinary.Tsirelson.Word
open Threshold.Physical (Legal)
variable {n : ℕ} {p : Rigid.Weights n} {j : Fin 8 → ℕ}
  {r : GapVector → Rigid.Site n → ℝ} {M R : GapVector → GapArray}

theorem signed_near_diagonal
    (hp : Rigid.GoodWeights p) (hj : Legal (Threshold.Physical.dim n) j)
    (hr : ContinuousAt r (Rigid.diagPoint p))
    (he : r (Rigid.diagPoint p) = Rigid.diagRoots p)
    (hM : ContinuousAt M (Rigid.diagPoint p))
    (hm : ∀ i, M (Rigid.diagPoint p) i i = Rigid.diagonalM p j i) :
    ∀ᶠ y in 𝓝 (Rigid.diagPoint p),
      signedGaps (limitingCoefficients (selected r (Rigid.labels hj) y) (M y)) := by
  have hs := Rigid.diagonal_signed hp.small.le hj
  apply hs.eventually (q := fun y =>
    limitingCoefficients (selected r (Rigid.labels hj) y) (M y))
  have hc (i) := (continuous_apply i).continuousAt.comp hr
  have hz : Tendsto (selected r (Rigid.labels hj)) (𝓝 (Rigid.diagPoint p))
      (𝓝 (Rigid.diagonalZ p j)) := by
    rw [← Rigid.selected_diag hj he]
    exact tendsto_pi_nhds.mpr fun i =>
      ((hc (Rigid.labels hj (some i))).sub (hc (Rigid.labels hj none))).tendsto
  have hd (i) : Tendsto (fun y => M y i i / selected r (Rigid.labels hj) y i)
      (𝓝 (Rigid.diagPoint p)) (𝓝 (Rigid.diagonalM p j i / Rigid.diagonalZ p j i)) := by
    rw [←hm i]
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM.tendsto i) i).div
      (tendsto_pi_nhds.mp hz i) (Rigid.diagonalZ_pos hp.small.le hj i).ne'
  exact fun i => (hd i).add (hd 7)

theorem eventual_signed_charts :
    ∀ᶠ n : ℕ in atTop, ∀ F : Rigid.WeightFamily n, ∀ᶠ k : ℕ in atTop,
      let p := F.weights k
      ∃ r : GapVector → Rigid.Site n → ℝ,
        AnalyticAt ℝ r (Rigid.diagPoint p) ∧ r (Rigid.diagPoint p) = Rigid.diagRoots p ∧
        ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j)
          (M R : GapVector → GapArray),
          (∀ᶠ y in 𝓝 (Rigid.diagPoint p), ContinuousAt M y ∧ ContinuousAt R y) →
          (∀ i, M (Rigid.diagPoint p) i i = Rigid.diagonalM p j i) →
          ∀ᶠ a in 𝓝 (Rigid.diagPoint p), ∃ᶠ x in 𝓝 a,
            AlgebraicIndependent ℚ x ∧ FullRank r x ∧
            Nonempty (InverseChart r (Rigid.labels hj) M R x) := by
  filter_upwards [eventual_diagonal_charts] with n hn
  intro F
  filter_upwards [hn F] with k hk
  obtain ⟨r,hr,he,hc⟩ := hk
  refine ⟨r,hr,he,?_⟩
  intro j hj M R hMR hm
  have hs := signed_near_diagonal (F.good k) hj hr.continuousAt he hMR.self_of_nhds.1 hm
  filter_upwards [hc,hMR.eventually_nhds.eventually_nhds,hs.eventually_nhds] with a ha hmr hsign
  apply (ha.and_eventually (hmr.and hsign)).mono
  rintro x ⟨hx,hcon,hsx⟩
  obtain ⟨hi,hf,h⟩ := hx _ (Rigid.labels_injective hj) rfl
  exact ⟨hi,hf,h M R (hcon.mono fun _ h => h.1) (hcon.mono fun _ h => h.2) hsx⟩

end SynchronousBinary.Tsirelson.AppendixA
