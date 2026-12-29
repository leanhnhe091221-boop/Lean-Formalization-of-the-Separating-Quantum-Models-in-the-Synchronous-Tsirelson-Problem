import SynchronousBinary.Tsirelson.ResponseLiftTrial
import SynchronousBinary.Tsirelson.ResponseLiftHessian

/-! Matrix-valued velocities on the physical projection tuple.
The estimates are in the unnormalized physical trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open GlobalCritical
open Phys (V amp riesz response)
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {d : ℕ} {A B : Type*}

def probe (g : Fin d → V d) (j : Fin d) := (g j).val + (1/(d:ℝ)) • (1 : Band.Mat d)

structure Test (c : Moments (Fin 4)) (r G : Fin 4 → Band.Mat d)
    (w : Fin d → Fin 4 → Band.Mat d) (g : Fin d → V d) : Prop where
  hr : ∀ i, r i * r i = r i
  hG : ∀ i, Commute (G i) (r i)
  hw : ∀ k i, r i * w k i + w k i * r i = w k i
  he : ∀ k i, bracket ((∑ j, w k j) + (∑ j, c i j • w k j) - (g k).val) (r i) +
    bracket (G i) (w k i) = 0

variable {c : Moments (Fin 4)} {r G : Fin 4 → Band.Mat d}
    {w : Fin d → Fin 4 → Band.Mat d} {g : Fin d → V d}

lemma Test.commutes (h : Test c r G w g) (k : Fin d) (i : Fin 4) :
    Commute (action c r G (w k) i - probe g k) (r i) := by
  rw [probe,← sub_sub]
  apply (action_commutes c r G (w k) (g k).val h.hr h.hG (h.hw k) (h.he k) i).sub_left
  change _ * _ = _ * _
  rw [smul_mul_assoc,mul_smul_comm,mul_one,one_mul]

variable [CStarAlgebra A] [CStarAlgebra B]
    (p : B ≃⋆ₐ[ℂ] Mat A d) (b : Fin d → A)

def trial (w : Fin d → Fin 4 → Band.Mat d) (i : Fin 4) :=
  p.symm (pack b (fun j => w j i))

@[simp] lemma map_trial (i : Fin 4) :
    p (trial p b w i) = pack b (fun j => w j i) := p.apply_symm_apply _

lemma trial_tangent (h : ∀ k i, r i * w k i + w k i * r i = w k i) {R : Fin 4 → B}
    (hp : ∀ i, p (R i) = tensor (r i) 1) (i : Fin 4) :
    R i * trial p b w i + trial p b w i * R i = trial p b w i := by
  refine p.injective (show p (R i * trial p b w i + trial p b w i * R i) = p (trial p b w i) from ?_)
  rw [map_add,map_mul,map_mul,hp,map_trial]
  exact pack_tangent b _ (r i) (fun k => h k i)

lemma trial_sum (H : V d →L[ℝ] V d) (g : Fin d → V d)
    (hs : ∀ k, ∑ i, w k i = (riesz H g k).val) :
    p (∑ i, trial p b w i) = amp (riesz H g) b := by
  rw [map_sum]
  simp only [map_trial,←map_sum]
  change pack b _ = pack b (fun k => (riesz H g k).val)
  exact congrArg (pack b) (funext fun k => by rw [Finset.sum_apply,hs])

lemma probe_read (g : Fin d → V d) (Y : Mat A d) (ht : Y.trace = 0) (k : Fin d) :
    read (probe g k) Y = read (g k).val Y := by
  have h : read (1:Band.Mat d) Y = Y.trace := by
    simp [read,Matrix.trace,Matrix.one_apply]
  have e : read (probe g k) Y =
      read (g k).val Y + (1/(d:ℝ)) • read (1:Band.Mat d) Y := by
    simp [read,probe,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rw [e,h,ht,smul_zero,add_zero]

def remainder (c : Moments (Fin 4)) (r G : Fin 4 → Band.Mat d)
    (w : Fin d → Fin 4 → Band.Mat d) (g : Fin d → V d) (i : Fin 4) (k : Fin d) :=
  action c r G (w k) i - probe g k

def tangential (r : Fin 4 → Band.Mat d) (M : Fin 4 → Fin d → Band.Mat d)
    (i : Fin 4) (k : Fin d) := off (r i) (M i k)

lemma normal_commute {R Z : Band.Mat d} (hr : R*R = R) :
    Commute (Z - off R Z) R := by
  have ht (Y : Band.Mat d) : R*(R*Y) = R*Y := by rw [←mul_assoc,hr]
  change _ * _ = _ * _
  unfold off
  noncomm_ring [hr,ht]

lemma Test.tangential_zero (h : Test c r G w g) :
    tangential r (remainder c r G w g) = 0 := by
  funext i k
  have hc := (h.commutes k i).eq
  let M := action c r G (w k) i - probe g k
  change M * r i = r i * M at hc
  change off (r i) M = 0
  have ht : r i*(r i*M) = r i*M := by rw [←mul_assoc,h.hr]
  unfold off
  noncomm_ring [h.hr i,hc,ht]
end SynchronousBinary.Tsirelson.Response.Lift
