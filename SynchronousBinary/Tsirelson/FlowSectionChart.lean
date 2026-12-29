import SynchronousBinary.Tsirelson.FlowSectionFamily
import SynchronousBinary.Tsirelson.ResponseChart

/-! Lemma 7.2, simultaneous estimates on a bounded family of frames.
One section in the product algebra supplies the common radii for the
forward and inverse charts and the derivative bounds. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Family
set_option maxHeartbeats 1000000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
  [∀ j, CompleteSpace (A j)] [∀ j, StarModule ℝ (A j)]
  (D : Family A)

/-- A single family of sections has the derivative estimates and the
uniform inverse chart at every amplification. -/
theorem uniform_chart (ho : D.product.OrbitExact) (k : ℕ) :
    ∃ (l : ∀ j, Fin 4 → A j → A j) (r K H : ℝ),
      0 < r ∧ 0 < K ∧ 0 < H ∧ D.SectionBounds l k r K H ∧ D.InverseBounds l := by
  classical
  obtain ⟨L,h0,ha,hd,he⟩ := D.product.section_exists
  obtain ⟨r,K,H,hr,hK,hH,hb⟩ := D.bounds_of_section k L h0 ha hd he
  refine ⟨component L,r,K,H,hr,hK,hH,hb,?_⟩
  exact D.uniform_inverse L he (D.product.chart ho L h0 ha hd he)

/-- The two directions of the section lemma with the first variation
of (7.2) and quadratic remainders controlled by one constant. -/
theorem chart_bounds (ho : D.product.OrbitExact) :
    ∃ H ε : ℝ, 0 < H ∧ 0 < ε ∧ ∀ j,
      (∀ x : A j, ‖x‖ < ε → star x = x → (D.F j).E x = 0 →
        ∃ S : Fin 4 → A j, (∀ i, star (S i) = S i ∧ S i * S i = 1) ∧
          ∑ i, D.w i • S i = D.b • (1:A j) + x ∧
          ∀ i, ‖S i - (D.F j).s i -
            bracket ((D.F j).T i x + (1/2:ℝ) • (D.F j).C 0 x) ((D.F j).s i)‖ ≤ H * ‖x‖^2) ∧
      (∀ Y : Fin 4 → A j, (∀ i, ‖Y i - (D.F j).s i‖ < ε) →
        (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
        ∃ x u : A j, star x = x ∧ (D.F j).E x = 0 ∧ star u * u = 1 ∧ u * star u = 1 ∧
          ∑ i, D.w i • (star u * Y i * u) = D.b • (1:A j) + x ∧
          ∀ i, ‖star u * Y i * u - (D.F j).s i -
            bracket ((D.F j).T i x + (1/2:ℝ) • (D.F j).C 0 x) ((D.F j).s i)‖ ≤ H * ‖x‖^2) := by
  obtain ⟨_,_,_,_,hr,_,hH,hb,hc⟩ := D.uniform_chart ho 3
  exact D.chart_bounds_of hr hH hb hc

end SynchronousBinary.Tsirelson.Response.Flow.Family
