import SynchronousBinary.Tsirelson.ContrastLocal
import SynchronousBinary.Tsirelson.CornerPhaseIncrement

/-! Uniform constants in the final passage from the two tangent
estimates to the local comparison. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d n : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

def probeVector (v : Family d) (i : Fin d) : V d :=
  project d (vecMulVec (v i) (v i) - (1/(d:ℝ)) • (1 : Mat d))

theorem probeVector_eq (v : Family d) (hv : OrthoRows v) : probeVector v = eigVec v hv := by
  funext i
  exact project_val (eigVec v hv i)

theorem continuous_probeVector (d : ℕ) : Continuous (probeVector (d:=d)) := by
  refine continuous_pi fun i => (project d).toContinuousLinearMap.continuous.comp ?_
  apply continuous_matrix
  intro j k
  simp only [Matrix.sub_apply,vecMulVec_apply]
  fun_prop

private theorem add_constant {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    {f : P → E} {p : P} (x : E) (h : ContinuousAt f p) :
    ContinuousAt (fun y => x + f y) p := continuousAt_const.add h

theorem continuous_response_at (p : Edges × V d) (L : Fin 4 → V d → Mat d)
    (hc : ContinuousAt (fun q : Edges × V d => hess (score q.1 L) q.2) p)
    (hu : IsUnit (1 + hess (score p.1 L) p.2)) (v : Family d) :
    ContinuousAt (fun q : TestPoint d =>
      response (1 + hess (score q.1.1 L) q.1.2) (probeVector q.2)) (p,v) := by
  have hh := add_constant (1 : V d →L[ℝ] V d) hc
  have hh' := hh.tendsto.comp (continuous_fst.tendsto (p,v))
  have hg' := ((continuous_probeVector d).tendsto v).comp (continuous_snd.tendsto (p,v))
  exact (response_continuous hu (probeVector v)).tendsto.comp (hh'.prodMk_nhds hg')

theorem local_response_bound (h : Section n L) :
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
    ∀ (v : Family (2*n+1)) (hv : OrthoRows v) (err : ℝ), 0 < err →
    ∀ᶠ q : TestPoint (2*n+1) in 𝓝 (p,v), ∀ hq : OrthoRows q.2,
      IsUnit (1 + hess (score q.1.1 L) q.1.2) ∧
      dist (physicalResponse L q.1.1 q.1.2 q.2 hq) (physicalResponse L p.1 p.2 v hv) ≤ err := by
  filter_upwards [(h.joint_hess 0).eventually_analyticAt,(invertible_near h).eventually_nhds]
    with p hc hu
  intro v hv err he
  have hh := continuous_response_at p L hc.continuousAt hu.self_of_nhds v
  filter_upwards [(continuous_fst.tendsto (p,v)).eventually hu,hh.eventually (Metric.ball_mem_nhds _ he)]
    with q hq' hdist
  intro hq
  refine ⟨hq',?_⟩
  unfold physicalResponse
  rw [←probeVector_eq _ hq,←probeVector_eq _ hv]
  exact (Metric.mem_ball.mp hdist).le

theorem accuracy_parameter (d : ℕ) {err : ℝ} (he : 0 < err) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ((d:ℝ)+2+4*(d:ℝ)^2)*η < err := by
  have h : ∀ᶠ η in 𝓝[>] (0:ℝ), ((d:ℝ)+2+4*(d:ℝ)^2)*η < err := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have ht : Continuous (fun η => ((d:ℝ)+2+4*(d:ℝ)^2)*η) := by fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨η,hη,hη',hη''⟩ := (h.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from
    self_mem_nhdsWithin).and ((show ∀ᶠ x in 𝓝 (0:ℝ), x ≤ 1 from ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨η,hη',hη'',hη⟩

theorem small_error (l : Fin d → ℝ) (C M : ℝ) {η b err : ℝ}
    (hb : 0 < b) (he : ((d:ℝ)+2+4*(d:ℝ)^2)*η < err) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ δ : ℝ, 0 < κ → κ < k → 0 < δ → δ < κ^2 →
      κ*δ < b ∧ 2*|κ| < b ∧ Lift.combinedError l C M κ δ κ η ≤ err := by
  let f := 𝓝 ((0:ℝ),(0:ℝ))
  have h₁ : Tendsto Prod.fst f (𝓝 (0:ℝ)) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd f (𝓝 (0:ℝ)) := continuous_snd.tendsto _
  have h₃ := (Lift.combinedError_tendsto l C M η h₁ h₂ h₁).eventually (ge_mem_nhds he)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h₃
  refine ⟨min (min r 1) (b/2),by positivity,?_⟩
  intro κ δ hk hk' hd hd'
  rw [lt_min_iff,lt_min_iff] at hk'
  obtain ⟨⟨hk₁,hk₂⟩,hk₃⟩ := hk'
  have hδ : δ < κ := hd'.trans_le (by nlinarith)
  refine ⟨(mul_lt_of_lt_one_right hk (hδ.trans hk₂)).trans (by linarith),
    by rw [abs_of_pos hk]; linarith, hr' (show (κ,δ) ∈ Metric.ball ((0:ℝ),(0:ℝ)) r from ?_)⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  simp [abs_of_pos hk,abs_of_pos hd,hk₁,hδ.trans hk₁]

end SynchronousBinary.Tsirelson.Response.Phys

