import SynchronousBinary.Tsirelson.FlowSectionUniform

/-! Localization of the product chart. If a tuple differs from the anchor
only in one component, the exact moment equation forces the coordinate x
of its inverse chart to vanish in every other component. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Family
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1100000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
  (D : Family A)

private theorem conjugate_sum {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [StarRing B]
    (L : Fin 4 → B) (w : Fin 4 → ℝ) (b : ℝ) (x u : B)
    (hs : ∑ i, w i • L i = b • (1:B) + x)
    (hu : star u * u = 1) (hy : ∑ i, w i • (u * L i * star u) = b • (1:B)) :
    x = 0 := by
  have e := congrArg (fun a => star u * a * u) hy
  have h (i : Fin 4) : star u * (w i • (u * L i * star u)) * u = w i • L i := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hu, one_mul,
      mul_assoc, hu, mul_one]
  simp only [Finset.mul_sum, Finset.sum_mul, h] at e
  simp only [mul_one, mul_smul_comm, smul_mul_assoc, hu] at e
  rwa [hs, add_eq_left] at e

variable [DecidableEq ι]

theorem supported {j : ι} {X U : lp A ∞} {L : Fin 4 → lp A ∞}
    (hs : ∑ i, D.product.w i • L i = D.product.b • (1:lp A ∞) + X)
    (hu : star U * U = 1)
    (h : ∀ k, k ≠ j → ∀ i, U k * L i k * star (U k) = (D.F k).s i) :
    X = lp.single ∞ j (X j) := by
  apply lp.ext
  funext k
  by_cases hk : k = j
  · subst k
    rw [lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ hk]
  have e := congrArg (fun z : lp A ∞ => z k) hs
  change (∑ i, D.product.w i • L i) k = D.product.b • (1 : A k) + X k at e
  rw [sum_apply, product_w, product_b, ← D.hw k, ← D.hb k] at e
  apply conjugate_sum (fun i => L i k) (D.F k).w (D.F k).b (X k) (U k) e
    (congrArg (fun z : lp A ∞ => z k) hu)
  simp only [h k hk]
  exact (D.F k).base

def embedTuple (j : ι) (Y : Fin 4 → A j) (i : Fin 4) : lp A ∞ :=
  D.product.s i + lp.single ∞ j (Y i - (D.F j).s i)

theorem embedTuple_self (j : ι) (Y : Fin 4 → A j) (i : Fin 4) :
    D.embedTuple j Y i j = Y i := by
  change (D.F j).s i + lp.single ∞ j (Y i - (D.F j).s i) j = Y i
  rw [lp.single_apply_self, add_sub_cancel]

theorem embedTuple_ne (j : ι) (Y : Fin 4 → A j) (i : Fin 4) {k : ι} (hk : k ≠ j) :
    D.embedTuple j Y i k = (D.F k).s i := by
  change (D.F k).s i + lp.single ∞ j (Y i - (D.F j).s i) k = _
  rw [lp.single_apply_ne _ _ _ hk, add_zero]

theorem embedTuple_syms (j : ι) (Y : Fin 4 → A j)
    (hY : ∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) (i : Fin 4) :
    star (D.embedTuple j Y i) = D.embedTuple j Y i ∧
      D.embedTuple j Y i * D.embedTuple j Y i = 1 := by
  have aux (k : ι) :
      star (D.embedTuple j Y i k) = D.embedTuple j Y i k ∧
        D.embedTuple j Y i k * D.embedTuple j Y i k = 1 := by
    by_cases hk : k = j
    · subst k
      rw [embedTuple_self]
      exact hY i
    rw [embedTuple_ne _ _ _ _ hk]
    exact ⟨(D.F k).star_s i,(D.F k).sq_s i⟩
  exact ⟨lp.ext (funext fun k => (aux k).1),lp.ext (funext fun k => (aux k).2)⟩
/-- A product chart with exact weighted sum restricts to charts with one
common inverse radius for a prescribed accuracy. -/
theorem uniform_inverse (L : Fin 4 → lp A ∞ → lp A ∞)
    (he : ∀ᶠ x in 𝓝 (0:lp A ∞), D.product.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∑ i, D.product.w i • L i x = D.product.b • (1:lp A ∞) + x)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in 𝓝 D.product.s,
      (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
      ∃ x u : lp A ∞, ‖x‖ < ε ∧ ‖u-1‖ < ε ∧ star x = x ∧ D.product.E x = 0 ∧
        star u * u = 1 ∧ u * star u = 1 ∧ ∀ i, Y i = u * L i x * star u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ Y : Fin 4 → A j,
      (∀ i, ‖Y i - (D.F j).s i‖ < δ) →
      (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
      ∃ x u : A j, ‖x‖ < ε ∧ ‖u-1‖ < ε ∧ star x = x ∧ (D.F j).E x = 0 ∧
        star u * u = 1 ∧ u * star u = 1 ∧ ∀ i, Y i = u * component L j i x * star u := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hc (min ε r) (lt_min hε hr))
  refine ⟨δ,hδ,fun j Y hY hsy => ?_⟩
  have hmem : D.embedTuple j Y ∈ Metric.ball D.product.s δ := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    intro i
    rw [Pi.sub_apply, embedTuple, add_sub_cancel_left,
      lp.norm_single (by simp : (0 : ENNReal) < ∞)]
    exact hY i
  obtain ⟨X,U,hX,hU,hXs,hE,hu1,hu2,hy⟩ := hu hmem (D.embedTuple_syms j Y hsy)
  have hXr : X ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp hX).2
  have hs : X = lp.single ∞ j (X j) := by
    apply D.supported (L := fun i => L i X) (hr' hXr hE hXs).2 hu1
    intro k hk i
    exact (congrArg (fun z : lp A ∞ => z k) (hy i).symm).trans
      (D.embedTuple_ne j Y i hk)
  refine ⟨X j,U j,(lp.norm_apply_le_norm ENNReal.top_ne_zero X j).trans_lt
    (lt_min_iff.mp hX).1,
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (U-1) j).trans_lt (lt_min_iff.mp hU).1,
    congrArg (fun z : lp A ∞ => z j) hXs, congrArg (fun z : lp A ∞ => z j) hE,
    congrArg (fun z : lp A ∞ => z j) hu1, congrArg (fun z : lp A ∞ => z j) hu2,?_⟩
  intro i
  change Y i = U j * L i (lp.single ∞ j (X j)) j * star (U j)
  rw [← hs]
  exact (D.embedTuple_self j Y i).symm.trans (congrArg (fun z : lp A ∞ => z j) (hy i))

end SynchronousBinary.Tsirelson.Response.Flow.Family
