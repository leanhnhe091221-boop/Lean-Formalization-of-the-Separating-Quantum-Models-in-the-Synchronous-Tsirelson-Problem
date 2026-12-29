import SynchronousBinary.Tsirelson.ThresholdFiveFlow
import SynchronousBinary.Tsirelson.RigidExceptions
import SynchronousBinary.Tsirelson.RigidField

/-! Selection of actual case-I weights arbitrarily close to equal weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Rigid Filter
open scoped ComplexOrder

open scoped Topology
namespace Physical
variable {m : ℕ}

/-- Regular case-I weights with nonzero numerators in both reciprocal columns. -/
structure Regular (s : Rigid.Params) (w : Rigid.Weights m) : Prop where
  independent : AlgebraicIndependent ℚ s
  avoids : Rigid.Avoids m s
  left : w.u = 1
  second : w.v = s 0
  third : w.w = s 1
  fourth : w.z = s 2
  slope : w.b = Rigid.slope m s
  sign : w.sign = -1
  admissible : Rigid.Admissible w
  h : w.h ≠ 0
  g : w.g ≠ 0
  bound : w.a ≤ 3

theorem regular_frequent (m : ℕ) :
    ∃ᶠ s : Rigid.Params in 𝓝 1, ∃ w : Rigid.Weights m, Regular s w := by
  have hf : ∃ᶠ s : Rigid.Params in 𝓝 1, AlgebraicIndependent ℚ s :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 3 1)
  have hu : ∀ᶠ s : Rigid.Params in 𝓝 1, s 0 < 2 :=
    (continuous_apply 0).continuousAt.eventually_lt continuousAt_const (by simp)
  apply (hf.and_eventually ((caseI_parameters m).and hu)).mono
  rintro s ⟨hi, hs, hu⟩
  have hav : Rigid.Avoids m s := by
    rintro ⟨k,r,v,y,z⟩ ha h₀
    have hp := proper_exception ha
    obtain ⟨_,h₁,h₂,h₃⟩ := generic_relation hi m k r v y z ((affine_zero _ _ _ _ _ _ _).mp h₀)
    exact hp.elim (fun h => h (sub_eq_zero.mpr h₁))
      (fun h => h.elim (fun e => e (sub_eq_zero.mpr h₂)) (fun e => e (sub_eq_zero.mpr h₃)))
  obtain ⟨w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hs hav
  refine ⟨w, hi, hav, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, ?_, ?_⟩
  · intro hz
    have eq : w.u = w.v := by
      unfold Weights.h at hz
      nlinarith only [hz, w.hu, w.hv]
    apply hi.transcendental 0
    rw [← h₂, ← eq, h₁]
    exact isAlgebraic_one
  · intro hz
    have eq : w.w = w.z := by
      unfold Weights.g at hz
      nlinarith only [hz, w.hw, w.hz]
    exact (by decide : (1:Fin 3) ≠ 2) (hi.injective (h₃.symm.trans (eq.trans h₄)))
  · unfold Weights.a
    linarith only [hu, h₁, h₂]

theorem nearby_of_regular {j : Fin 8 → ℕ}
    (h : ∀ᶠ s : Rigid.Params in 𝓝 1, ∀ w : Rigid.Weights m, Regular s w →
      DirectionsFive w.a w.b w.h w.g j) : NearbyFive m j := by
  let S := {s : Rigid.Params | ∃ w : Rigid.Weights m,
    Regular s w ∧ DirectionsFive w.a w.b w.h w.g j}
  have he : (1 : Rigid.Params) ∈ closure S := by
    apply mem_closure_iff_frequently.mpr
    apply ((regular_frequent m).and_eventually h).mono
    rintro s ⟨⟨w, hw⟩, ht⟩
    exact ⟨w, hw, ht w hw⟩
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp he
  change ∀ n, ∃ w : Rigid.Weights m,
    Regular (s n) w ∧ DirectionsFive w.a w.b w.h w.g j at hs
  choose w hw hd using hs
  refine ⟨fun n => (w n).a, fun n => (w n).b, fun n => (w n).h, fun n => (w n).g, ?_, ?_,
    fun n => ⟨(w n).hb.ne', (hw n).h, (hw n).g, hd n⟩⟩
  · have h₁ := (tendsto_pi_nhds.mp ht 0).const_add (1:ℝ)
    rw [show 1+(1:Rigid.Params) 0 = (2:ℝ) by simp; norm_num] at h₁
    exact h₁.congr fun n => by rw [Weights.a, (hw n).left, (hw n).second]
  · have h₂ := (slope_continuous m).continuousAt.tendsto.comp ht
    rw [slope_one] at h₂
    exact h₂.congr fun n => (hw n).slope.symm

end Physical
end SynchronousBinary.Tsirelson.Threshold
