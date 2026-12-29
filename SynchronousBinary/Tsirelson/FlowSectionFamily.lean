import SynchronousBinary.Tsirelson.FlowSectionInverse
import SynchronousBinary.Tsirelson.FlowSectionQuadratic
import SynchronousBinary.Tsirelson.ResponseSection

/-! The local section with common bounds on any bounded family of
amplifications at fixed physical weights. The construction supplies
bounds to each prescribed finite order (in particular, order three). -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Family
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
  (D : Family A)

/-- Exact section, its first variation, and uniform estimates. -/
def SectionBounds (l : ∀ j, Fin 4 → A j → A j) (k : ℕ) (r K H : ℝ) : Prop :=
  ∀ j, (∀ i, l j i 0 = (D.F j).s i) ∧
    (∀ i x, (D.F j).E x = 0 →
      fderiv ℝ (l j i) 0 x = bracket ((D.F j).T i x + (1/2:ℝ) • (D.F j).C 0 x)
        ((D.F j).s i)) ∧
    ∀ x : A j, ‖x‖ < r →
      (∀ i, AnalyticAt ℝ (l j i) x ∧ ∀ n : ℕ, n ≤ k → ‖iteratedFDeriv ℝ n (l j i) x‖ ≤ K) ∧
      ((D.F j).E x = 0 → star x = x →
        (∀ i, star (l j i x) = l j i x ∧ l j i x * l j i x = 1) ∧
          ∑ i, D.w i • l j i x = D.b • (1:A j) + x ∧
        ∀ i, ‖l j i x - (D.F j).s i -
          bracket ((D.F j).T i x + (1/2:ℝ) • (D.F j).C 0 x) ((D.F j).s i)‖ ≤ H * ‖x‖^2)

/-- The neighborhoods for joint conjugation are uniform over the family. -/
def InverseBounds (l : ∀ j, Fin 4 → A j → A j) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ Y : Fin 4 → A j,
    (∀ i, ‖Y i - (D.F j).s i‖ < δ) →
    (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
    ∃ x u : A j, ‖x‖ < ε ∧ ‖u-1‖ < ε ∧ star x = x ∧ (D.F j).E x = 0 ∧
      star u * u = 1 ∧ u * star u = 1 ∧ ∀ i, Y i = u * l j i x * star u

variable [∀ j, CompleteSpace (A j)]

theorem bounds_of_section [DecidableEq ι] (k : ℕ) (L : Fin 4 → lp A ∞ → lp A ∞)
    (h0 : ∀ i, L i 0 = D.product.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, D.product.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (D.product.T i x + (1/2:ℝ) • D.product.C 0 x)
        (D.product.s i))
    (he : ∀ᶠ x in 𝓝 (0:lp A ∞), D.product.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∑ i, D.product.w i • L i x = D.product.b • (1:lp A ∞) + x) :
    ∃ r K H : ℝ, 0 < r ∧ 0 < K ∧ 0 < H ∧ D.SectionBounds (component L) k r K H := by
  obtain ⟨r,hr,K,hK,hb⟩ := D.uniform_of_section k L h0 ha hd he
  obtain ⟨H,hH,hq⟩ := quadratic_family L ha
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp hq
  refine ⟨min r ρ,K,H,lt_min hr hρ,hK,hH, fun j => ⟨(hb j).1,(hb j).2.1,?_⟩⟩
  intro x hx
  obtain ⟨hb',he'⟩ := (hb j).2.2 x (lt_min_iff.mp hx).1
  refine ⟨hb',fun hE hs => ?_⟩
  obtain ⟨hy,hw⟩ := he' hE hs
  rw [D.hw j,D.hb j] at hw
  refine ⟨hy,hw,fun i => ?_⟩
  let X : lp A ∞ := lp.single ∞ j x
  have hX : X j = x := lp.single_apply_self _ _ _
  have hnorm : ‖X‖ = ‖x‖ := lp.norm_single (by simp : (0:ENNReal) < ∞) _ _
  have hmem : X ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_zero_right,hnorm]
    exact (lt_min_iff.mp hx).2
  have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (L i X - L i 0 - fderiv ℝ (L i) 0 X) j).trans (hρ' hmem i)
  rw [hnorm,h0,hd i X (D.single_E j hE)] at h
  change ‖L i X j - (D.F j).s i -
    bracket ((D.F j).T i (X j) + (1/2:ℝ) • D.product.C 0 X j) ((D.F j).s i)‖ ≤ H * ‖x‖^2 at h
  rw [product_C_zero,hX] at h
  exact h

omit [∀ j, CompleteSpace (A j)] [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)] in
/-- Uniform first-order approximations in both directions with exact moment. -/
theorem chart_bounds_of {l : ∀ j, Fin 4 → A j → A j} {k : ℕ} {r K H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hb : D.SectionBounds l k r K H)
    (hc : D.InverseBounds l) :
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
  obtain ⟨δ,hδ,hy⟩ := hc r hr
  refine ⟨H,min r δ,hH,lt_min hr hδ,fun j => ⟨?_,?_⟩⟩
  · intro x hx hs hE
    exact ⟨fun i => l j i x, ((hb j).2.2 x (lt_min_iff.mp hx).1).2 hE hs⟩
  · intro Y hY hs
    obtain ⟨x,u,hx,_,hx',hE,hu,hu',h⟩ := hy j Y (fun i => (lt_min_iff.mp (hY i)).2) hs
    have huY (i : Fin 4) : star u * Y i * u = l j i x := by
      rw [h i, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
    refine ⟨x,u,hx',hE,hu,hu',?_⟩
    simp only [huY]
    exact (((hb j).2.2 x hx).2 hE hx').2

variable [∀ j, StarModule ℝ (A j)]

/-- Uniform analytic sections without any orbit exactness assumption. -/
theorem uniform_section (k : ℕ) :
    ∃ (l : ∀ j, Fin 4 → A j → A j) (r K H : ℝ),
      0 < r ∧ 0 < K ∧ 0 < H ∧ D.SectionBounds l k r K H := by
  classical
  obtain ⟨L,h0,ha,hd,he⟩ := D.product.section_exists
  exact ⟨component L,D.bounds_of_section k L h0 ha hd he⟩

end SynchronousBinary.Tsirelson.Response.Flow.Family
