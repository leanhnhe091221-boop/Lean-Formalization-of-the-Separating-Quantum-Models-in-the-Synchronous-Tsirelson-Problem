import SynchronousBinary.Tsirelson.FlowSectionVaryingSolver

/-! The four bounded path operators on families of possibly different
Banach algebras. The norm bounds do not involve any physical parameter. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1000000
local notation "I" => unitInterval

section Bounds
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem const_bound : ‖(ContinuousLinearMap.const ℝ I : B →L[ℝ] C(I,B))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl

theorem end_bound : ‖(ContinuousMap.evalCLM ℝ 1 : C(I,B) →L[ℝ] B)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact x.norm_coe_le_norm _

theorem σ_bound : ‖σ B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t => ?_
  rw [σ_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (x.norm_coe_le_norm t)

theorem J_bound [CompleteSpace B] : ‖J B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t => ?_
  rw [J_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖x‖) (fun _ _ => x.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

theorem map_bound {L : B →L[ℝ] B} {K : ℝ} (h : ‖L‖ ≤ K) :
    ‖L.compLeftContinuous ℝ I‖ ≤ K := by
  have hk := (norm_nonneg _).trans h
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro x
  refine (ContinuousMap.norm_le _ (mul_nonneg hk (norm_nonneg _))).mpr fun t => ?_
  exact (L.le_of_opNorm_le h (x t)).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hk)

end Bounds

variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)]
local notation "Z∞" => lp A ∞
local notation "PA" => (fun j => C(I,A j))
local notation "P∞" => lp PA ∞

def constant : Z∞ →L[ℝ] P∞ :=
  lift (X := A) (Y := PA) (fun _ => ContinuousLinearMap.const ℝ I)
    zero_le_one (fun _ => const_bound)

def endpoint : P∞ →L[ℝ] Z∞ :=
  lift (X := PA) (Y := A) (fun _ => ContinuousMap.evalCLM ℝ 1)
    zero_le_one (fun _ => end_bound)

def time : P∞ →L[ℝ] P∞ :=
  lift (X := PA) (Y := PA) (fun j => σ (A j)) zero_le_one (fun _ => σ_bound)

def integrate [∀ j, CompleteSpace (A j)] : P∞ →L[ℝ] P∞ :=
  lift (X := PA) (Y := PA) (fun j => J (A j)) zero_le_one (fun _ => J_bound)

theorem integrate_ev [∀ j, CompleteSpace (A j)] (x : P∞) (j : ι) :
    integrate x j = J (A j) (x j) := rfl

theorem constant_ev (x : Z∞) (j : ι) :
    constant x j = ContinuousMap.const I (x j) := rfl

theorem endpoint_ev (x : P∞) (j : ι) :
    endpoint x j = x j 1 := rfl

variable [∀ j, StarRing (A j)] [∀ j, NormedStarGroup (A j)] (F : Varying A)

def paths : Varying PA where
  F j := frame (F.F j)
  K := F.K
  hK := F.hK
  hw j i := F.hw j i
  hs j i := (ContinuousMap.norm_le _ F.hK).mpr (fun _ => F.hs j i)
  hE j := map_bound (F.hE j)
  hT j i := map_bound (F.hT j i)
  hU j i := map_bound (F.hU j i)

variable [∀ j, NormOneClass (A j)] [∀ j, CompleteSpace (A j)]

theorem integrate_C (x : Z∞) :
    endpoint (integrate (F.paths.C 0 (constant x))) = F.C 0 x := by
  apply lp.ext
  funext j
  rw [endpoint_ev,integrate_ev,C_ev F.paths F.paths.good_zero,C_ev F F.good_zero]
  have eq : (F.paths.F j).C 0 (constant x j) = ContinuousMap.const I ((F.F j).C 0 (x j)) := by
    apply ContinuousMap.ext
    intro t
    exact C_apply (F.F j) (frame (F.F j)).good_zero _ t
  change J (A j) ((F.paths.F j).C 0 (constant x j)) 1 = (F.F j).C 0 (x j)
  rw [eq,J_const_one]

omit [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)] [∀ j, NormedStarGroup (A j)]
  [∀ j, CompleteSpace (A j)] in
theorem unit_ev {u : P∞} (h : IsUnit u) (j : ι) : IsUnit (u j) := by
  let e : P∞ →* C(I,A j) := ⟨⟨fun x => x j,rfl⟩,fun _ _ => rfl⟩
  exact h.map e

end SynchronousBinary.Tsirelson.Response.Flow.Varying
