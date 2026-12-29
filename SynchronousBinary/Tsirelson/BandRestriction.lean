import SynchronousBinary.Tsirelson.BandFace
import SynchronousBinary.Approximation

/-! Restrict the scalar-face transfer to an arbitrary selection of simple labels.
A common increasing penalty makes every other projection vanish. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Filter Topology Response
open scoped ComplexOrder CStarAlgebra
variable {n d : ℕ}

def pull (e : Fin n ↪ Fin d) (p : Response.Data d) : Response.Data n :=
  fun i j => p (e i) (e j)

open scoped Classical in
def fee (e : Fin n ↪ Fin d) (j : Fin d) : ℝ := if j ∈ Set.range e then 0 else 1

lemma sum_embedding {A : Type*} [AddCommMonoid A] (e : Fin n ↪ Fin d)
    (f : Fin d → A) (hf : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ j, f (e j) := by
  classical
  rw [← Finset.sum_image e.injective.injOn]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i (by simpa using hi)).symm

theorem pad_scalar (e : Fin n ↪ Fin d) {p : Response.Data n} {η : ℝ} (h : ScalarSum η p) :
    ∃ q : Response.Data d, ScalarSum η q ∧ lin (fee e) q = 0 ∧ pull e q = p := by
  obtain ⟨r,hr⟩ := h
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
  refine ⟨q, ⟨w, ?_⟩, ?_, ?_⟩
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


theorem fee_nonneg (e : Fin n ↪ Fin d) {q : Response.Data d} (r : NormalTracialRealization q)
    (i : Fin d) : 0 ≤ fee e i * q i i := by
  have hp := (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg (r.projections i)))).1
  rw [(r.isProjection i).isSelfAdjoint.star_eq,← r.moments] at hp
  exact mul_nonneg (by unfold fee; split_ifs <;> norm_num) hp

theorem pull_scalar (e : Fin n ↪ Fin d) {q : Response.Data d} {η : ℝ} (h : ScalarSum η q)
    (hz : lin (fee e) q = 0) (A : Response.Data d) (l : Fin n → ℝ) :
    ScalarSum η (pull e q) ∧
    combined (Function.extend e l 0) A q = combined l (pull e A) (pull e q) := by
  obtain ⟨r,hr⟩ := h
  have h0 (i) (hi : i ∉ Set.range e) : r.projections i = 0 := by
    have hf := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ => fee_nonneg e r j)).mp hz i (Finset.mem_univ _)
    apply r.faithful
    apply Complex.ext
    · simpa [fee,hi,(r.isProjection i).isSelfAdjoint.star_eq,r.moments] using hf
    · exact (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg _))).2.symm
  have hE (i) (hi : i ∉ Set.range e) (j) : q i j = 0 ∧ q j i = 0 := by
    simp [r.moments,h0 i hi]
  let w : NormalTracialRealization (pull e q) := {
    Hilbert := r.Hilbert
    algebra := r.algebra
    trace := r.trace
    normalized := r.normalized
    cyclic := r.cyclic
    faithful := r.faithful
    normal := r.normal
    finite := r.finite
    projections := fun i => r.projections (e i)
    isProjection := fun i => r.isProjection (e i)
    moments := fun i j => r.moments (e i) (e j) }
  constructor
  · refine ⟨w, ?_⟩
    rw [sum_embedding e _ h0] at hr
    exact hr
  · unfold combined quad lin pull
    congr 1
    · rw [sum_embedding e _ (fun i hi => Finset.sum_eq_zero fun j _ => by
        rw [(hE i hi j).1,mul_zero])]
      exact Finset.sum_congr rfl fun i _ => sum_embedding e _ fun j hj => by
        rw [(hE j hj _).2,mul_zero]
    · rw [sum_embedding e _ (fun i hi => by rw [(hE i hi i).1,mul_zero])]
      simp only [e.injective.extend_apply]


theorem zero_fee_transfer (e : Fin n ↪ Fin d) {A : Response.Data d} (ht : FaceTransfers A)
    (η : ℝ) (l : Fin d → ℝ) (p : Response.Data d) (hp : ScalarSum η p)
    (hz : lin (fee e) p = 0) :
    ∃ q, MatrixApproximable q ∧ ScalarSum η q ∧ lin (fee e) q = 0 ∧
      combined l A q ≤ combined l A p := by
  let c (k : ℕ) : ℝ := k+1
  have step (k : ℕ) : ∃ q, MatrixApproximable q ∧ ScalarSum η q ∧
      combined l A q + c k * lin (fee e) q ≤ combined l A p := by
    obtain ⟨q,hq,hs,hc⟩ := ht η (fun i => l i + c k * fee e i) p hp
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
  intro η l p hp
  obtain ⟨v,hv,hz,he⟩ := pad_scalar e hp
  obtain ⟨q,hq,hs,hf,hc⟩ := zero_fee_transfer e ht η (Function.extend e l 0) v hv hz
  obtain ⟨hu,h₁⟩ := pull_scalar e hs hf A l
  have h₂ := (pull_scalar e hv hz A l).2
  rw [h₁,h₂,he] at hc
  exact ⟨pull e q,matrixApproximable_reindex _ hq e,hu,hc⟩

theorem face_scale {A : Response.Data d} (ht : FaceTransfers A) {c : ℝ} (hc : 0 < c) :
    FaceTransfers (fun i j => c * A i j) := by
  intro η l p hp
  obtain ⟨q,hq,hs,h⟩ := ht η (fun i => l i / c) p hp
  have he (u : Response.Data d) :
      quad (fun i j => c * A i j) u + lin l u = c * (quad A u + lin (fun i => l i / c) u) := by
    simp only [quad,lin,mul_add,Finset.mul_sum,mul_assoc,← mul_assoc c (l _ / c),
      mul_div_cancel₀ _ hc.ne']
  exact ⟨q,hq,hs,by rw [he,he]; exact mul_le_mul_of_nonneg_left h hc.le⟩

end SynchronousBinary.Tsirelson.Band
