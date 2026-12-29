import SynchronousBinary.Tsirelson.EmbeddingSelection
import SynchronousBinary.Tsirelson.EmbeddingResponse

/-! §12.2–3. Pointwise passage from the moving threshold comparison
to (12.2). A finite tuple can always be chosen to beat both the tracial
competitor and the physical anchor, up to any given tolerance. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Filter Topology Threshold Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d k : ℕ}

/-- A threshold objective, with all its parameters allowed to vary. -/
structure Objective where
  n : ℕ
  C : Data 4
  b : Fin 4 → ℝ
  a : ℝ
  y : Fin n → ℝ
  nonneg : 0 ≤ a

namespace Objective

def finite (q : Objective) (P : Fin 4 → CMatrix k) : ℝ :=
  thresholdScore (matrixTrace k) q.C q.b q.a q.y P

def value (q : Objective) (z : Band.System) : ℝ :=
  thresholdScore z.2.trace q.C q.b q.a q.y z.2.projections

def Compared (q : Objective) (z : Band.System) : Prop :=
  ∃ w ∈ Band.matrixLimits, q.value w ≤ q.value z

theorem compared_of_transfer (q : Objective) (z : Band.System)
    (ht : SpectralTransfer q.n q.C q.b q.a q.y) : q.Compared z := ht z

/-- Joint selection against a given tracial trial and the anchor.
Only the tracial trial requires a transfer hypothesis. -/
theorem select (q : Objective) (hd : 0 < d) (z : Band.System) (ht : q.Compared z)
    (R : Fin 4 → CMatrix d) (hr : ∀ i, IsStarProjection (R i)) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : Fin 4 → CMatrix (d*k), (∀ i, IsStarProjection (P i)) ∧
      q.finite P ≤ q.finite R + ε ∧ q.finite P ≤ q.value z + ε := by
  rcases le_total (q.finite R) (q.value z) with h | h
  · refine ⟨1,by decide,?_⟩
    rw [Nat.mul_one]
    exact ⟨R,hr,by linarith,by linarith⟩
  obtain ⟨w,hw,hle⟩ := ht
  obtain ⟨k,hk,P,hp,hcost⟩ := finite_threshold hd w hw q.C q.b q.nonneg q.y he
  change q.finite P < q.value w + ε at hcost
  exact ⟨k,hk,P,hp,by linarith,by linarith⟩

end Objective

/-- Bounds for one choice of κ, μ and δ. Both bounds use the same
subtracted baseline, including the linear constant coming from B = Q−1/2.
In the lower bound it suffices to treat competitors in the indicated
window around the anchor. -/
structure Comparison (l : Fin d → ℝ) (A m : Data d) (err : ℝ) where
  q : Objective
  z : Band.System
  transfer : q.Compared z
  R : Fin 4 → CMatrix d
  projections : ∀ i, IsStarProjection (R i)
  baseline : ℝ
  t : ℝ
  pos : 0 < t
  window : ℝ
  width : 0 < window
  trial : (d : ℝ) * (q.value z - baseline) / t^2 ≤ lin l m - quad A m / 2 + err
  lower : ∀ k : ℕ, 0 < k → ∀ P : Fin 4 → CMatrix (d*k), (∀ i, IsStarProjection (P i)) →
    q.finite P ≤ q.finite R + window →
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      lin l (matrixMoments Q) - quad A (matrixMoments Q) / 2 ≤
        (d : ℝ) * (q.finite P - baseline) / t^2 + err

variable {l : Fin d → ℝ} {A m : Data d} {err : ℝ}

theorem Comparison.select (s : Comparison l A m err) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ p : Data d, MatrixApproximable p ∧
      lin l p - quad A p / 2 ≤ lin l m - quad A m / 2 + (2 * err + η) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := sq_pos_of_pos s.pos
  let ε := min s.window (η * s.t^2 / d)
  have he : 0 < ε := lt_min s.width (by positivity)
  obtain ⟨k,hk,P,hp,hr,hcost⟩ := s.q.select hd s.z s.transfer s.R s.projections he
  obtain ⟨Q,hQ,h⟩ := s.lower k hk P hp (hr.trans (add_le_add_right (min_le_left ..) _))
  refine ⟨matrixMoments Q,matrixRealizable_approximable _ ⟨k,hk,Q,fun i =>
    ⟨(hQ i).isIdempotentElem.eq,(hQ i).isSelfAdjoint.star_eq⟩,rfl⟩,?_⟩
  have hgap : (d:ℝ) * (s.q.finite P - s.baseline) / s.t^2 ≤
      d * (s.q.value s.z - s.baseline) / s.t^2 + η := by
    have he' : ε * d ≤ η * s.t^2 := (le_div_iff₀ hd').mp (min_le_right ..)
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ ht]
    linarith only [he',mul_le_mul_of_nonneg_left hcost hd'.le]
  linarith only [h,s.trial,hgap]

/-- Varying Hessians and arbitrarily small threshold errors give the
comparison on actual closed matrix moments. -/
theorem comparison_limit (hd : 0 < d) {B : ℕ → Data d} (hB : Tendsto B atTop (𝓝 A))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (s : ∀ n, Comparison l (B n) m (e n)) :
    ∃ p : Data d, MatrixApproximable p ∧
      lin l p - quad A p / 2 ≤ lin l m - quad A m / 2 := by
  let η (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp hs using fun n => (s n).select hd (η := η n) (by unfold η; positivity)
  have compact : IsCompact {p : Data d | MatrixApproximable p} := matrixApproximable_isCompact
  obtain ⟨q,hq,φ,hφ,hlim⟩ := compact.tendsto_subseq (x := p) hp
  have hc : Continuous (fun z : Data d × Data d => lin l z.2 - quad z.1 z.2 / 2) := by
    unfold lin quad
    fun_prop
  have hb := hB.comp hφ.tendsto_atTop
  have left := (hc.tendsto (A,q)).comp (hb.prodMk_nhds hlim)
  have right := (hc.tendsto (A,m)).comp (hb.prodMk_nhds (tendsto_const_nhds (x := m)))
  have h := le_of_tendsto_of_tendsto' left
    (right.add (((he.const_mul 2).add hη).comp hφ.tendsto_atTop)) (fun n => hs (φ n))
  exact ⟨q,hq,by simpa only [mul_zero,add_zero] using h⟩

def ComparedAt (A : Data d) (l : Fin d → ℝ) (m : Data d) : Prop :=
  ∃ (B : ℕ → Data d) (e : ℕ → ℝ), Tendsto B atTop (𝓝 A) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ n, Nonempty (Comparison l (B n) m (e n))

theorem ComparedAt.transfer (h : ComparedAt A l m) (hd : 0 < d) :
    ∃ p : Data d, MatrixApproximable p ∧
      lin l p - quad A p / 2 ≤ lin l m - quad A m / 2 := by
  obtain ⟨B,e,hB,he,h⟩ := h
  exact comparison_limit hd hB he (fun n => Classical.choice (h n))

theorem transfers_of_comparisons (hd : 0 < d)
    (h : ∀ l m, m ∈ D d → ComparedAt A l m) : Transfers A :=
  fun l m hm => (h l m hm).transfer hd

theorem restricted_of_comparisons (hd : 0 < d)
    (h : ∀ l m, Restricted.Model m → ComparedAt A l m) : Restricted.Transfers A :=
  fun l m hm => (h l m hm).transfer hd

end SynchronousBinary.Tsirelson.Response
