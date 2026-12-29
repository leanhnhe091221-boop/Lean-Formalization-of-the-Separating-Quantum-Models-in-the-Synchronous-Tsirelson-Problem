import SynchronousBinary.Tsirelson.EmbeddingResponse
import SynchronousBinary.Tsirelson.BandRestriction

/-! §§13–15. The source factor and its trace are unchanged by padding
and by restriction of labels. Limits only use compactness on the matrix
side of the comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Restricted
open Band Response Filter Topology
open scoped ComplexOrder CStarAlgebra

variable {n d : ℕ}

theorem pad_scalar (e : Fin n ↪ Fin d) {p : Response.Data n} {η : ℝ} (h : ScalarSum η p) (src : Model p) :
    ∃ q : Response.Data d, ScalarSum η q ∧ Model q ∧ lin (fee e) q = 0 ∧ pull e q = p := by
  obtain ⟨r,hN,h5⟩ := src
  have hr := h.realization r
  let Q := Function.extend e r.projections 0
  have hQ (i) : Q (e i) = r.projections i := e.injective.extend_apply _ _ _
  have h0 (i) (hi : i ∉ Set.range e) : Q i = 0 := Function.extend_apply' _ _ _ hi
  let q := fun i j => (r.trace (Q i * Q j)).re
  have hP (i) : IsStarProjection (Q i) := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [hQ]
      exact r.isProjection j
    · rw [h0 _ hi]
      exact IsStarProjection.zero _
  let w : NormalTracialRealization q := {
    Hilbert := r.Hilbert
    algebra := r.algebra
    trace := r.trace
    normalized := r.normalized
    cyclic := r.cyclic
    faithful := r.faithful
    normal := r.normal
    finite := r.finite
    projections := Q
    isProjection := hP
    moments := fun _ _ => rfl }
  refine ⟨q, ⟨w, ?_⟩, ⟨w,hN,h5⟩, ?_, ?_⟩
  · change ∑ i, Q i = (η:ℂ) • (1:r.algebra.toStarSubalgebra)
    rw [sum_embedding e Q h0]
    simp only [hQ]; exact hr
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ Set.range e
    · simp [fee,hi]
    · simp [q,h0 _ hi]
  · funext i j
    simp only [pull,q,hQ,r.moments]


theorem zero_fee_transfer (e : Fin n ↪ Fin d) {A : Response.Data d} (ht : FaceTransfers A)
    (η : ℝ) (l : Fin d → ℝ) (p : Response.Data d) (hp : ScalarSum η p) (src : Model p)
    (hz : lin (fee e) p = 0) :
    ∃ q, MatrixApproximable q ∧ ScalarSum η q ∧ lin (fee e) q = 0 ∧
      combined l A q ≤ combined l A p := by
  let c (k : ℕ) : ℝ := k+1
  have step (k : ℕ) : ∃ q, MatrixApproximable q ∧ ScalarSum η q ∧
      combined l A q + c k * lin (fee e) q ≤ combined l A p := by
    obtain ⟨q,hq,hs,hc⟩ := ht η (fun i => l i + c k * fee e i) p hp src
    have hl (u : Response.Data d) : lin (fun i => l i + c k * fee e i) u =
        lin l u + c k * lin (fee e) u := by
      simp only [lin,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    rw [hl,hl,hz,mul_zero,add_zero,← add_assoc] at hc
    exact ⟨q,hq,hs,hc⟩
  choose q hq hs hc using step
  have hn k : 0 ≤ lin (fee e) (q k) := Finset.sum_nonneg fun i _ =>
    fee_nonneg e (hs k).choose i
  have hk : IsCompact {q : Response.Data d | MatrixApproximable q} := matrixApproximable_isCompact
  obtain ⟨u,hu,φ,hφ,hlim⟩ := hk.tendsto_subseq (x := q) hq
  have hD : u ∈ D d :=
    (binary_commuting_iff u).mp (Cqa_sub_Cqc d ((binary_approx_iff u).mpr hu))
  have hL := combined_limit l (tendsto_const_nhds (x := A)) hlim
  refine ⟨u,hu,(loss_zero_iff η hD).mp ?_,?_,?_⟩
  · have hcont : Continuous (loss η (d := d)) := by unfold loss; fun_prop
    refine tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
      (tendsto_const_nhds.congr' (.of_forall fun k => ?_))
    exact ((loss_zero_iff η (show q (φ k) ∈ D d from ⟨(hs (φ k)).choose⟩)).mpr
      (hs (φ k))).symm
  · have hcont : Continuous (lin (fee e)) := by unfold lin; fun_prop
    have he : Tendsto (fun k => 1 / c (φ k)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hB := ((tendsto_const_nhds (x := combined l A p)).sub hL).mul he
    rw [mul_zero] at hB
    refine tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
      (squeeze_zero (fun k => hn (φ k)) (fun k => ?_) hB)
    change lin (fee e) (q (φ k)) ≤ (combined l A p - combined l A (q (φ k))) * (1/c (φ k))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by unfold c; positivity),mul_comm]
    exact le_sub_iff_add_le'.mpr (hc (φ k))
  · exact le_of_tendsto_of_tendsto' hL tendsto_const_nhds fun k =>
      (le_add_of_nonneg_right (mul_nonneg (by unfold c; positivity) (hn (φ k)))).trans (hc (φ k))

theorem face_pull (e : Fin n ↪ Fin d) {A : Response.Data d} (ht : FaceTransfers A) :
    FaceTransfers (pull e A) := by
  intro η l p hp src
  obtain ⟨v,hv,hmodel,hz,he⟩ := pad_scalar e hp src
  obtain ⟨q,hq,hs,hf,hc⟩ := zero_fee_transfer e ht η (Function.extend e l 0) v hv hmodel hz
  obtain ⟨hu,h₁⟩ := pull_scalar e hs hf A l
  have h₂ := (pull_scalar e hv hz A l).2
  rw [h₁,h₂,he] at hc
  exact ⟨pull e q,matrixApproximable_reindex _ hq e,hu,hc⟩

theorem face_scale {A : Response.Data d} (ht : FaceTransfers A) {c : ℝ} (hc : 0 < c) :
    FaceTransfers (fun i j => c * A i j) := by
  intro η l p hp src
  obtain ⟨q,hq,hs,h⟩ := ht η (fun i => l i / c) p hp src
  have he (u : Response.Data d) :
      quad (fun i j => c * A i j) u + lin l u = c * (quad A u + lin (fun i => l i / c) u) := by
    simp only [quad,lin,mul_add,Finset.mul_sum,mul_assoc,← mul_assoc c (l _ / c),
      mul_div_cancel₀ _ hc.ne']
  exact ⟨q,hq,hs,by rw [he,he]; exact mul_le_mul_of_nonneg_left h hc.le⟩

/-- Diagonal terms are linear on projection tuples. -/
theorem face_diagonal {A B : Response.Data d} (ht : FaceTransfers A)
    (h : ∀ i j, i ≠ j → A i j = B i j) : FaceTransfers B := by
  intro η l m hm src
  let v i := l i + B i i - A i i
  have he (p : Response.Data d) : quad B p + lin l p = quad A p + lin v p := by
    simp only [quad,lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ (fun j => B i j * p i j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => A i j * p i j) (Finset.mem_univ i)]
    have hx : (∑ j ∈ Finset.univ.erase i, B i j * p i j) =
        ∑ j ∈ Finset.univ.erase i, A i j * p i j :=
      Finset.sum_congr rfl fun j hj => by rw [h i j (Finset.ne_of_mem_erase hj).symm]
    rw [hx]
    unfold v
    ring
  obtain ⟨p,hp,hp',hc⟩ := ht η v m hm src
  exact ⟨p,hp,hp',by rw [he,he]; exact hc⟩

theorem face_limit {A : ℕ → Response.Data d} {M : Response.Data d}
    (ht : ∀ k, FaceTransfers (A k)) (ha : Tendsto A atTop (𝓝 M)) : FaceTransfers M := by
  intro η l p hp src
  choose q hq hs hc using fun k => ht k η l p hp src
  have hk : IsCompact {q : Response.Data d | MatrixApproximable q} := matrixApproximable_isCompact
  obtain ⟨u,hu,φ,hφ,hlim⟩ := hk.tendsto_subseq (x := q) hq
  have hD : u ∈ D d :=
    (binary_commuting_iff u).mp (Cqa_sub_Cqc d ((binary_approx_iff u).mpr hu))
  refine ⟨u,hu,(loss_zero_iff η hD).mp ?_,?_⟩
  · have hcont : Continuous (loss η (d := d)) := by unfold loss; fun_prop
    refine tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
      (tendsto_const_nhds.congr' (.of_forall fun k => ?_))
    exact ((loss_zero_iff η (show q (φ k) ∈ D d from ⟨(hs (φ k)).choose⟩)).mpr
      (hs (φ k))).symm
  · have hA := ha.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto' (combined_limit l hA hlim)
      (combined_limit l hA (tendsto_const_nhds (x := p))) (fun k => hc (φ k))

/-- Off-diagonal limits modulo a common scalar shift suffice. The shift
is removed before the limit, so it need not be bounded. -/
theorem face_limit_off_diagonal {A : ℕ → Response.Data d} {M : Response.Data d}
    (c : ℕ → ℝ) (ht : ∀ k, FaceTransfers (A k))
    (ha : ∀ i j, i ≠ j → Tendsto (fun k => A k i j - c k) atTop (𝓝 (M i j))) :
    FaceTransfers M := by
  let B := fun k i j => if i = j then M i i else A k i j - c k
  apply face_limit (A := B)
  · intro k
    have hf : FaceTransfers (fun i j => A k i j - c k) :=
      (ht k).congr (fun i j => by ring)
    exact face_diagonal hf (fun i j hij => by simp [B,hij])
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : i = j
    · subst j
      simp [B]
    · simpa [B,h] using ha i j h

end SynchronousBinary.Tsirelson.Restricted

