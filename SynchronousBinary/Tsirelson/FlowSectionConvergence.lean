import SynchronousBinary.Tsirelson.FlowSectionSpeedLift

/-! Entrywise convergence of the physical data controls the velocity,
bilinear trace adjoints, all amplification bounds and the field response. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology Word.Shift
open scoped Matrix.Norms.L2Operator
namespace Generators
variable {J : Type*} {l : Filter J}

private theorem expand_linear (T : Mat ι →ₗ[ℂ] Mat ι) (X : Mat ι) :
    T X = ∑ j, ∑ k, X j k • T (Matrix.single j k 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have he : Matrix.single j k (X j k) = X j k • Matrix.single j k (1:ℂ) := by
    ext a b
    simp [Matrix.single_apply]
  rw [he,map_smul]

theorem tendsto_mass {T : J → Mat ι →ₗ[ℂ] Mat ι} {T₀ : Mat ι →ₗ[ℂ] Mat ι}
    (hT : ∀ j k, Tendsto (fun a => T a (Matrix.single j k 1)) l
      (𝓝 (T₀ (Matrix.single j k 1)))) :
    Tendsto (fun a => mass (T a)) l (𝓝 (mass T₀)) := by
  unfold mass
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun b _ => ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hT j k) b) i).norm

structure Converges (l : Filter J) {p : J → Block ι} {p₀ : Block ι}
    (g : ∀ a, Generators (p a)) (g₀ : Generators p₀) : Prop where
  weights : ∀ i, Tendsto (fun a => (p a).w i) l (𝓝 (p₀.w i))
  anchor : ∀ i, Tendsto (fun a => (p a).s i) l (𝓝 (p₀.s i))
  basis : ∀ i j k, Tendsto (fun a => (g a).T i (Matrix.single j k 1)) l
    (𝓝 (g₀.T i (Matrix.single j k 1)))

namespace Converges
variable {p : J → Block ι} {p₀ : Block ι} {g : ∀ a, Generators (p a)} {g₀ : Generators p₀}
    (h : Converges l g g₀) {X : J → Mat ι} {X₀ : Mat ι}
include h

theorem op (i : Fin 4) (hx : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun a => (g a).T i (X a)) l (𝓝 (g₀.T i X₀)) := by
  rw [show (fun a => (g a).T i (X a)) = fun a =>
      ∑ j, ∑ k, X a j k • (g a).T i (Matrix.single j k 1) from
    funext fun _ => expand_linear _ _, expand_linear (g₀.T i) X₀]
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx j) k).smul (h.basis i j k)

theorem dual (i : Fin 4) (hx : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun a => (g a).U i (X a)) l (𝓝 (g₀.U i X₀)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  exact ((continuous_id.matrix_trace : Continuous (fun M : Mat ι => M.trace)).tendsto _).comp
    ((h.basis i k j).mul hx)

theorem velocity (i : Fin 4) (hx : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun a => (g a).speed i (X a)) l (𝓝 (g₀.speed i X₀)) := by
  have hd (j : Fin 4) : Tendsto (fun a => D ((p a).s j) ((g a).T j (X a))) l
      (𝓝 (D (p₀.s j) (g₀.T j X₀))) :=
    ((h.op j hx).mul (h.anchor j)).sub ((h.anchor j).mul (h.op j hx))
  have hc : Tendsto (fun a => (g a).correction (X a)) l (𝓝 (g₀.correction X₀)) := by
    simp only [correction_apply]
    exact tendsto_const_nhds.smul (tendsto_finsetSum _ fun j _ =>
      (h.weights j).smul (h.dual j (hd j)))
  have hm := (h.op i hx).add hc
  exact (hm.mul (h.anchor i)).sub ((h.anchor i).mul hm)

theorem mass_T (i : Fin 4) :
    Tendsto (fun a => mass ((g a).T i)) l (𝓝 (mass (g₀.T i))) :=
  tendsto_mass (h.basis i)

theorem mass_U (i : Fin 4) :
    Tendsto (fun a => mass ((g a).U i)) l (𝓝 (mass (g₀.U i))) :=
  tendsto_mass (fun _ _ => h.dual i tendsto_const_nhds)

theorem mass_speed (i : Fin 4) :
    Tendsto (fun a => mass ((g a).speed i)) l (𝓝 (mass (g₀.speed i))) :=
  tendsto_mass (fun _ _ => h.velocity i tendsto_const_nhds)

theorem dK {b : J → Parameters} {b₀ : Parameters}
    (hw : ∀ i, Tendsto (fun a => (b a).w i) l (𝓝 (b₀.w i)))
    (ha₂ : Tendsto (fun a => (b a).a₂) l (𝓝 b₀.a₂))
    (ha₁ : Tendsto (fun a => (b a).a₁) l (𝓝 b₀.a₁))
    (hu : Tendsto (fun a => (b a).u) l (𝓝 b₀.u))
    (hv : Tendsto (fun a => (b a).v) l (𝓝 b₀.v))
    (hz : Tendsto (fun a => (b a).z) l (𝓝 b₀.z))
    (hx : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun a => (g a).dK (b a) (X a)) l (𝓝 (g₀.dK b₀ X₀)) := by
  have m (i : Fin 4) := (hw i).smul (h.anchor i)
  have d (i : Fin 4) := (hw i).smul (h.velocity i hx)
  have s := (m 0).add (m 1)
  have u := (m 0).sub (m 1)
  have v := (m 2).sub (m 3)
  have ds := (d 0).add (d 1)
  have du := (d 0).sub (d 1)
  have dv := (d 2).sub (d 3)
  exact ((((ha₂.smul ((ds.mul s).add (s.mul ds))).add (ha₁.smul ds)).add
    (hu.smul du)).add (hv.smul dv)).add
      (hz.smul (((du.mul v).add (u.mul dv)).add ((dv.mul u).add (v.mul du))))

/-- A single local bound on all data needed to amplify the gauge section
and its velocity. -/
theorem bounded :
    ∃ K : ℝ, 1 ≤ K ∧ mass (E (ι := ι)) ≤ K ∧ ∀ᶠ a in l, ∀ i,
      |(p a).w i| ≤ K ∧ mass ((g a).T i) ≤ K ∧
      mass ((g a).U i) ≤ K ∧ mass ((g a).speed i) ≤ K := by
  let B := fun i => |p₀.w i| + mass (g₀.T i) + mass (g₀.U i) + mass (g₀.speed i)
  obtain ⟨K,hK⟩ := (Set.finite_range B).bddAbove
  let M := max (K+1) (max 1 (mass (E (ι := ι))))
  refine ⟨M,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),eventually_all.mpr fun i => ?_⟩
  have ht := ((((h.weights i).abs.add (h.mass_T i)).add (h.mass_U i)).add (h.mass_speed i))
  have hb : B i < M := lt_of_lt_of_le
    (lt_of_le_of_lt (hK (Set.mem_range_self i)) (lt_add_one _)) (le_max_left _ _)
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with a ha
  have hn (F : Mat ι →ₗ[ℂ] Mat ι) : 0 ≤ mass F := by unfold mass; positivity
  have h₁ := hn ((g a).T i)
  have h₂ := hn ((g a).U i)
  have h₃ := hn ((g a).speed i)
  have h₀ := abs_nonneg ((p a).w i)
  change |(p a).w i| + mass ((g a).T i) + mass ((g a).U i) + mass ((g a).speed i) < M at ha
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Converges
end Generators
end SynchronousBinary.Tsirelson.Physical
