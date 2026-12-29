import SynchronousBinary.Tsirelson.ResponseGauge
import SynchronousBinary.Tsirelson.FlowSectionPrimitive

/-! Pointwise physical frame on the Banach algebra of continuous paths. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
local notation "I" => unitInterval
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [ContinuousStar A]

/-- A fixed frame acts at each time with unchanged physical coefficients. -/
def frame (F : Frame A) : Frame C(I,A) where
  w := F.w
  b := F.b
  s i := ContinuousMap.const I (F.s i)
  E := F.E.compLeftContinuous ℝ I
  T i := (F.T i).compLeftContinuous ℝ I
  U i := (F.U i).compLeftContinuous ℝ I
  star_s i := ContinuousMap.ext fun _ => F.star_s i
  sq_s i := ContinuousMap.ext fun _ => F.sq_s i
  base := by
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.sum_apply]
    exact F.base
  idem x := ContinuousMap.ext fun t => F.idem (x t)
  star_E x := ContinuousMap.ext fun t => F.star_E (x t)
  E_s i x := ContinuousMap.ext fun t => F.E_s i (x t)
  E_br x y := ContinuousMap.ext fun t => F.E_br (x t) (y t)
  adj i x y := ContinuousMap.ext fun t => F.adj i (x t) (y t)
  E_U i x := ContinuousMap.ext fun t => F.E_U i (x t)
  star_T i x := ContinuousMap.ext fun t => F.star_T i (x t)
  star_U i x := ContinuousMap.ext fun t => F.star_U i (x t)
  lift x := by
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.sum_apply]
    exact F.lift (x t)
  dual x := by
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.sum_apply]
    exact F.dual (x t)

variable (F : Frame A)
@[simp] theorem frame_w : (frame F).w = F.w := rfl
@[simp] theorem frame_b : (frame F).b = F.b := rfl
@[simp] theorem frame_s (i : Fin 4) (t : I) : (frame F).s i t = F.s i := rfl
@[simp] theorem frame_E (x : C(I,A)) (t : I) : (frame F).E x t = F.E (x t) := rfl
@[simp] theorem frame_T (i : Fin 4) (x : C(I,A)) (t : I) :
    (frame F).T i x t = F.T i (x t) := rfl
@[simp] theorem frame_U (i : Fin 4) (x : C(I,A)) (t : I) :
    (frame F).U i x t = F.U i (x t) := rfl

theorem J_E [CompleteSpace A] (x : C(I,A)) :
    J A ((frame F).E x) = (frame F).E (J A x) := J_comp F.E x

theorem σ_E (x : C(I,A)) :
    σ A ((frame F).E x) = (frame F).E (σ A x) :=
  ContinuousMap.ext fun t => (F.E.map_smul (t:ℝ) (x t)).symm

end SynchronousBinary.Tsirelson.Response.Flow
