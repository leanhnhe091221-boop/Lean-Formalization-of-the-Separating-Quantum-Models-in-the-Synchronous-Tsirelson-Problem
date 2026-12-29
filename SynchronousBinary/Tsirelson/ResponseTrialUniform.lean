import SynchronousBinary.Tsirelson.ResponseLiftPair
import SynchronousBinary.Tsirelson.ResponseTrialBound

/-! Uniform normal and tangential estimates from the limiting
commutator equation. The tangential coefficient tends to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open Phys (V)
open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {d : ℕ} {ι : Type*} {l : Filter ι}
  {c₀ : Moments (Fin 4)} {r₀ G₀ : Fin 4 → Band.Mat d}
  {w₀ : Fin d → Fin 4 → Band.Mat d} {g₀ : Fin d → V d}
  {c : ι → Moments (Fin 4)} {r G : ι → Fin 4 → Band.Mat d}
  {w : ι → Fin d → Fin 4 → Band.Mat d} {g : ι → Fin d → V d}

theorem remainder_tendsto (hc : Tendsto c l (𝓝 c₀)) (hr : Tendsto r l (𝓝 r₀))
    (hG : Tendsto G l (𝓝 G₀)) (hw : Tendsto w l (𝓝 w₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun a => remainder (c a) (r a) (G a) (w a) (g a)) l
      (𝓝 (remainder c₀ r₀ G₀ w₀ g₀)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  have hz (j : Fin 4) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw k) j
  have hA := (tendsto_pi_nhds.mp hG i).mul
    ((tendsto_const_nhds (x := (1:Band.Mat d))).sub
      (tendsto_pi_nhds.mp hr i) |>.sub (tendsto_pi_nhds.mp hr i))
  have hk : Tendsto (fun a => (g a k).val) l (𝓝 (g₀ k).val) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hg k)
  unfold remainder action probe
  exact (((tendsto_finsetSum _ fun j _ => hz j).add
    (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp hc i) j).smul (hz j))).add
    ((hA.mul (hz i)).add ((hz i).mul hA))).sub (hk.add tendsto_const_nhds)

theorem tangential_tendsto {M : ι → Fin 4 → Fin d → Band.Mat d}
    {M₀ : Fin 4 → Fin d → Band.Mat d}
    (hr : Tendsto r l (𝓝 r₀)) (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun a => tangential (r a) (M a)) l (𝓝 (tangential r₀ M₀)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  have h := tendsto_pi_nhds.mp hr i
  have h' := (tendsto_const_nhds (x := (1:Band.Mat d))).sub h
  have hm := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) k
  unfold tangential off
  exact ((h.mul hm).mul h').add ((h'.mul hm).mul h)

lemma packBound_nonneg (x : Fin d → Band.Mat d) : 0 ≤ packBound x := by
  unfold packBound
  positivity

@[simp] lemma packBound_zero : packBound (0 : Fin d → Band.Mat d) = 0 := by
  simp [packBound]

theorem Test.uniform (h : Test c₀ r₀ G₀ w₀ g₀)
    (hc : Tendsto c l (𝓝 c₀)) (hr : Tendsto r l (𝓝 r₀))
    (hG : Tendsto G l (𝓝 G₀)) (hw : Tendsto w l (𝓝 w₀)) (hg : Tendsto g l (𝓝 g₀)) :
    ∃ (N : ℝ) (δ : ι → ℝ), 0 ≤ N ∧ (∀ a, 0 ≤ δ a) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ a in l, ∀ i : Fin 4,
        let M := remainder (c a) (r a) (G a) (w a) (g a)
        packBound (M i - tangential (r a) M i) ≤ N ∧
        packBound (tangential (r a) M i) ≤ δ a := by
  let M := fun a => remainder (c a) (r a) (G a) (w a) (g a)
  let M₀ := remainder c₀ r₀ G₀ w₀ g₀
  let T := fun a => tangential (r a) (M a)
  have hM : Tendsto M l (𝓝 M₀) := remainder_tendsto hc hr hG hw hg
  have hT : Tendsto T l (𝓝 0) := h.tangential_zero ▸ tangential_tendsto hr hM
  let b (X : Fin 4 → Fin d → Band.Mat d) := ∑ i, packBound (X i)
  have hb : Continuous b := continuous_finsetSum _ fun i _ =>
    (packBound_continuous d).comp (continuous_apply i)
  have hb' (X) : 0 ≤ b X := Finset.sum_nonneg fun i _ => packBound_nonneg _
  have le (X : Fin 4 → Fin d → Band.Mat d) (i : Fin 4) : packBound (X i) ≤ b X :=
    Finset.single_le_sum (fun _ _ => packBound_nonneg _) (Finset.mem_univ i)
  refine ⟨b M₀ + 1, fun a => b (T a), add_nonneg (hb' _) zero_le_one,
    fun a => hb' _,?_,?_⟩
  · have hz : b 0 = 0 := by simp [b]
    simpa only [Function.comp_def,hz] using (hb.tendsto _).comp hT
  · have hn : Tendsto (fun a => M a - T a) l (𝓝 M₀) := by
      simpa only [sub_zero] using hM.sub hT
    filter_upwards [((hb.tendsto _).comp hn).eventually
      (ge_mem_nhds (lt_add_one _))] with a ha
    intro i
    exact ⟨(le (M a - T a) i).trans ha,le (T a) i⟩

end SynchronousBinary.Tsirelson.Response.Lift
