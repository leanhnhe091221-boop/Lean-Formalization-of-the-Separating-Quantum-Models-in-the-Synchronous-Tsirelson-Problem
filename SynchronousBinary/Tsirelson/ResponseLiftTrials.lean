import SynchronousBinary.Tsirelson.ResponseLiftEstimate
import SynchronousBinary.Tsirelson.EmbeddingTrials

/-! Uniform trial fields for matrix lower and tracial upper bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open Filter Topology
open Phys (V)
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {d : ℕ} {D : GlobalCritical.Data} {r : Fin 4 → Band.Mat d}
    {w : Fin d → Fin 4 → Band.Mat d} {g : Fin d → V d} {H : V d →L[ℝ] V d}
    {C N δ α t : ℝ}

theorem PhysicalTest.trials (h : PhysicalTest D r w H g C N δ) (ht : 0 < t) (a : ℝ) :
    Trials H g D r C t (trialError d C N δ a t) a := by
  intro A B _ _ _ _ _ _ _ _ θ τ p q _ hτ _ cyc hdec hdiag R hR hr hα Q hq
  exact TrialEstimate.ofPhysical p θ τ cyc hdec D hτ q hdiag hR hr Q hq h hα ht

theorem PhysicalTest.enlarge (h : PhysicalTest D r w H g C N δ) {C' : ℝ} (hc : C ≤ C') :
    PhysicalTest D r w H g C' N δ :=
  {h with hC := fun i => (h.hC i).trans hc}

theorem PhysicalTest.trials_le (h : PhysicalTest D r w H g C N δ) (ht : 0 < t)
    {a η : ℝ} (he : trialError d C N δ a t ≤ η) : Trials H g D r C t η a := by
  intro A B _ _ _ _ _ _ _ _ θ τ p q hθ hτ cyθ cyc hdec hdiag R hR hr hα Q hq
  obtain ⟨W,hw,h₁,h₂,h₃⟩ := h.trials ht a θ τ p q hθ hτ cyθ cyc hdec hdiag R hR hr hα Q hq
  exact ⟨W,hw,h₁.trans (add_le_add le_rfl he),h₂,fun P hp hv =>
    (h₃ P hp hv).trans (add_le_add le_rfl he)⟩

theorem trialError_nonneg (d : ℕ) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (he : 0 ≤ δ) (ha : 0 ≤ α) (ht : 0 ≤ t) : 0 ≤ trialError d C N δ α t := by
  unfold trialError
  positivity

theorem trialError_tendsto (d : ℕ) (C N : ℝ) {ι : Type*} {l : Filter ι}
    {δ α t : ι → ℝ} (he : Tendsto δ l (𝓝 0)) (ha : Tendsto α l (𝓝 0))
    (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => trialError d C N (δ i) (α i) (t i)) l (𝓝 0) := by
  unfold trialError
  simpa only [mul_zero,zero_mul,add_zero] using!
    (((ht.const_mul (N*C^2)).add (he.mul_const C)).const_mul 4 |>.const_mul (d:ℝ)).add
      ((((ha.const_mul 8).mul_const C).mul_const C).const_mul (d:ℝ))

theorem trial_error_small (d : ℕ) (C N : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ (κ δ ρ : ℝ), 0 < κ → κ < b → 0 < δ → δ < κ^2 →
      0 ≤ ρ → ρ < b → trialError d C N ρ (27*κ) (κ*δ) ≤ η := by
  let F : ℝ × ℝ × ℝ → ℝ := fun z => trialError d C N z.2.2 (27*z.1) (z.1*z.2.1)
  have hf : Continuous F := by unfold F trialError; fun_prop
  have h0 : F 0 = 0 := by simp [F,trialError]
  have hh : ∀ᶠ z in 𝓝 (0:ℝ × ℝ × ℝ), F z ≤ η :=
    (hf.tendsto 0).eventually (ge_mem_nhds (h0.trans_lt hη))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min b 1,lt_min hb zero_lt_one,fun κ δ ρ hk hk' hd hd' hr hr' =>
    @hb' (κ,δ,ρ) ?_⟩
  have hk1 := (lt_min_iff.mp hk').2
  have hd1 : δ < κ := hd'.trans_le (by nlinarith)
  simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,
    sub_zero,abs_of_pos hk,abs_of_pos hd,abs_of_nonneg hr,max_lt_iff]
  exact ⟨(lt_min_iff.mp hk').1,hd1.trans (lt_min_iff.mp hk').1,(lt_min_iff.mp hr').1⟩

end SynchronousBinary.Tsirelson.Response.Lift
