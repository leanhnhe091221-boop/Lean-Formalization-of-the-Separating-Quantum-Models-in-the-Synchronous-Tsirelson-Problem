import SynchronousBinary.Tsirelson.ThresholdAmplify
import Mathlib.Analysis.CStarAlgebra.lpSpace

/-! A tracial state on a bounded product of varying tensor powers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter TracialUltrapower
open scoped ComplexOrder

open scoped ENNReal Topology

namespace Bundle
variable (B : ℕ → Model)
local instance nontriv (i : ℕ) : Nontrivial (B i).A :=
  ⟨⟨1, 0, fun h => one_ne_zero ((B i).unit.symm.trans
    ((congrArg (B i).tr h).trans (map_zero _)))⟩⟩

abbrev Fib (i : ℕ) := (B i).A
abbrev Space := lp (Fib B) ∞
local instance sectionCStar : CStarAlgebra (Space B) := {}
local instance (priority := 2000) sectionOrder : PartialOrder (Space B) :=
  CStarAlgebra.spectralOrder _
local instance sectionStarOrder : StarOrderedRing (Space B) :=
  CStarAlgebra.spectralOrderedRing (Space B)

abbrev U := hyperfilter ℕ
def limit (a : Space B) : ℂ := limUnder (U : Filter ℕ) (fun i => (B i).tr (a i))

def ev (i : ℕ) : Space B →⋆ₐ[ℂ] (B i).A where
  toFun a := a i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

lemma converges (a : Space B) :
    Tendsto (fun i => (B i).tr (ev B i a)) (U : Filter ℕ) (𝓝 (limit B a)) := by
  apply tendsto_nhds_limUnder
  let g (i : ℕ) := (B i).tr (ev B i a)
  have bd (i : ℕ) : g i ∈ Metric.closedBall (0:ℂ) ‖a‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_trace_le_traceTwoNorm (B i).tr (B i).unit _).trans
      (traceTwoNorm_le (B i).tr (B i).unit _)).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) ‖a‖).ultrafilter_le_nhds (U.map g)
    (le_principal_iff.mpr (by
      change ∀ᶠ i in (U : Filter ℕ), g i ∈ Metric.closedBall 0 ‖a‖
      exact Eventually.of_forall bd))
  exact ⟨z, hz⟩

def limLin : Space B →ₗ[ℂ] ℂ where
  toFun := limit B
  map_add' a b := by
    apply tendsto_nhds_unique (converges B _)
    simpa only [map_add] using (converges B a).add (converges B b)
  map_smul' z a := by
    apply tendsto_nhds_unique (converges B _)
    simpa only [map_smul, RingHom.id_apply] using (converges B a).const_smul z

def limState : Space B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (limLin B) (by
    intro a ha
    change 0 ≤ limit B a
    apply ge_of_tendsto (converges B a)
    exact Eventually.of_forall fun i =>
      (B i).tr.map_nonneg (map_nonneg (ev B i) ha))

def joint : Model where
  A := Space B
  tr := limState B
  unit := by
    apply tendsto_nhds_unique (converges B 1)
    simp only [map_one, fun i => (B i).unit]
    exact tendsto_const_nhds
  cyclic a b := by
    apply tendsto_nhds_unique (converges B (a*b))
    change Tendsto _ _ (𝓝 (limit B (b*a)))
    simpa only [map_mul, fun i => (B i).cyclic (ev B i a) (ev B i b)] using converges B (b*a)

variable {B} {D : Model}
def lift (π : ∀ i, D.A →⋆ₐ[ℂ] (B i).A) : D.A →⋆ₐ[ℂ] (joint B).A where
  toFun a := ⟨fun i => π i a, memℓp_infty <| by
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact NonUnitalStarAlgHom.norm_apply_le (π i) a⟩
  map_zero' := lp.ext (funext (fun i => map_zero (π i)))
  map_one' := lp.ext (funext (fun i => map_one (π i)))
  map_add' a b := lp.ext (funext (fun i => map_add (π i) a b))
  map_mul' a b := lp.ext (funext (fun i => map_mul (π i) a b))
  map_star' a := lp.ext (funext (fun i => map_star (π i) a))
  commutes' z := lp.ext (funext (fun i => (π i).commutes z))

lemma lift_trace (π : ∀ i, D.A →⋆ₐ[ℂ] (B i).A)
    (hp : ∀ i a, (B i).tr (π i a) = D.tr a) (a : D.A) :
    (joint B).tr (lift π a) = D.tr a := by
  apply tendsto_nhds_unique (converges B (lift π a))
  change Tendsto (fun i => (B i).tr (π i a)) _ _
  simp only [hp]
  exact tendsto_const_nhds

def proj (P : ∀ i, (B i).A) (hp : ∀ i, IsStarProjection (P i)) : (joint B).A :=
  ⟨P, memℓp_infty <| by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hp i).norm_le⟩

lemma proj_isProj (P : ∀ i, (B i).A) (hp : ∀ i, IsStarProjection (P i)) :
    IsStarProjection (proj P hp) :=
  ⟨lp.ext (funext (fun i => (hp i).isIdempotentElem.eq)),
    lp.ext (funext (fun i => (hp i).isSelfAdjoint.star_eq))⟩

lemma proj_trace (P : ∀ i, (B i).A) (hp : ∀ i, IsStarProjection (P i))
    (ht : ∀ i, (B i).tr (P i) = 1/2) : (joint B).tr (proj P hp) = 1/2 := by
  apply tendsto_nhds_unique (converges B (proj P hp))
  change Tendsto (fun i => (B i).tr (P i)) _ _
  simp only [ht]
  exact tendsto_const_nhds

lemma gram_zero (a : (joint B).A)
    (h : Tendsto (fun i => ‖(B i).tr.toPreGNS (ev B i a)‖) atTop (𝓝 0)) :
    (joint B).tr (star a * a) = 0 := by
  apply tendsto_nhds_unique (converges B (star a * a))
  simp only [map_mul, map_star]
  have h' := ((Complex.continuous_ofReal.tendsto _).comp h).pow 2
  simp only [Function.comp_def, PositiveLinearMap.preGNS_norm_sq,
    PositiveLinearMap.ofPreGNS_toPreGNS, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0)] at h'
  exact h'.mono_left Nat.hyperfilter_le_atTop

end Bundle
end SynchronousBinary.Tsirelson.Threshold
