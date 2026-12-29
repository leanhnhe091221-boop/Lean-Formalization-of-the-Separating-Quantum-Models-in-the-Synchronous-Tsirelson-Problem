import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.Star

/-! The Volterra primitive and multiplication by the time coordinate on
the Banach space of continuous paths, used for Lemma 7.2. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
local notation "I" => unitInterval
variable {A : Type*} [NormedAddCommGroup A]

/-- Extension by the endpoint values. -/
def extend (x : C(I,A)) (t : ℝ) : A := x (Set.projIcc 0 1 zero_le_one t)

theorem continuous_extend (x : C(I,A)) : Continuous (extend x) :=
  x.continuous.comp continuous_projIcc

@[simp] theorem extend_coe (x : C(I,A)) (t : I) : extend x t = x t := by
  rw [extend, Set.projIcc_val]

@[simp] theorem extend_zero (x : C(I,A)) : extend x 0 = x 0 := extend_coe x 0
@[simp] theorem extend_one (x : C(I,A)) : extend x 1 = x 1 := extend_coe x 1

variable [NormedSpace ℝ A]

variable (A) in
/-- Multiplication by the time variable on the unit interval. -/
def σ : C(I,A) →L[ℝ] C(I,A) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => (t : ℝ) • x t, continuous_subtype_val.smul x.continuous⟩
      map_add' := fun x y => ContinuousMap.ext fun t => smul_add (t : ℝ) (x t) (y t)
      map_smul' := fun r x => ContinuousMap.ext fun t => smul_comm (t : ℝ) r (x t) }
    1 fun x => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun t => ?_
      change ‖(t : ℝ) • x t‖ ≤ ‖x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (x.norm_coe_le_norm t)

@[simp] theorem σ_apply (x : C(I,A)) (t : I) : σ A x t = (t : ℝ) • x t := rfl

theorem extend_σ (x : C(I,A)) (t : ℝ) (ht : t ∈ I) :
    extend (σ A x) t = t • extend x t := by
  rw [extend, σ_apply, extend, Set.projIcc_of_mem _ ht]

variable [CompleteSpace A]

private theorem deriv_primitive (x : C(I,A)) (t : ℝ) :
    HasDerivAt (fun v => ∫ s in (0:ℝ)..v, extend x s) (extend x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend x).intervalIntegrable _ _)
    (continuous_extend x).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_extend x).continuousAt

variable (A) in
/-- Integration from time zero, as a bounded real-linear map on paths. -/
def J : C(I,A) →L[ℝ] C(I,A) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), extend x s,
        (continuous_iff_continuousAt.mpr fun t => (deriv_primitive x t).continuousAt).comp
          continuous_subtype_val⟩
      map_add' := fun x y => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add ((continuous_extend x).intervalIntegrable 0 (t:ℝ))
          ((continuous_extend y).intervalIntegrable _ _)
      map_smul' := fun r x => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul r (extend x) }
    1 fun x => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun t => ?_
      change ‖∫ s in (0:ℝ)..(t:ℝ), extend x s‖ ≤ ‖x‖
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖x‖) (fun _ _ => x.norm_coe_le_norm _)).trans ?_
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

theorem J_apply (x : C(I,A)) (t : I) :
    J A x t = ∫ s in (0:ℝ)..(t:ℝ), extend x s := rfl

@[simp] theorem J_zero (x : C(I,A)) : J A x 0 = 0 := by
  rw [J_apply, Set.Icc.coe_zero, intervalIntegral.integral_same]

theorem J_const (a : A) (t : I) :
    J A (ContinuousMap.const I a) t = (t : ℝ) • a := by
  rw [J_apply]
  change (∫ _s in (0:ℝ)..(t:ℝ), a) = _
  rw [intervalIntegral.integral_const, sub_zero]

@[simp] theorem J_const_one (a : A) : J A (ContinuousMap.const I a) 1 = a := by
  rw [J_const, Set.Icc.coe_one, one_smul]

theorem hasDerivAt_J (x : C(I,A)) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (extend (J A x)) (extend x t) t := by
  apply (deriv_primitive x t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [extend, Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hs), J_apply]

theorem apply_eq_of_deriv_zero (x : C(I,A))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend x) 0 t) (t : I) : x t = x 0 := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:A))
    t.2.1 (continuous_extend x).continuousOn
    (fun s hs => h s ⟨hs.1,hs.2.trans_le t.2.2⟩) intervalIntegrable_const
  simpa using (sub_eq_zero.mp (show extend x t - extend x 0 = 0 from
    eq.symm.trans (by simp)))

theorem eq_of_deriv_zero (x : C(I,A))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend x) 0 t) : x 1 = x 0 :=
  apply_eq_of_deriv_zero x h 1


theorem J_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (L : A →L[ℝ] B) (x : C(I,A)) :
    J B (L.compLeftContinuous ℝ I x) = L.compLeftContinuous ℝ I (J A x) :=
  ContinuousMap.ext fun t =>
    L.intervalIntegral_comp_comm ((continuous_extend x).intervalIntegrable 0 (t:ℝ))

variable [StarAddMonoid A] [StarModule ℝ A] [ContinuousStar A]

theorem J_star (x : C(I,A)) : J A (star x) = star (J A x) :=
  J_comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap x

omit [CompleteSpace A] in
theorem σ_star (x : C(I,A)) : σ A (star x) = star (σ A x) := by
  apply ContinuousMap.ext
  intro t
  change (t:ℝ) • star (x t) = star ((t:ℝ) • x t)
  rw [star_smul, star_trivial (t:ℝ)]

end SynchronousBinary.Tsirelson.Response.Flow
