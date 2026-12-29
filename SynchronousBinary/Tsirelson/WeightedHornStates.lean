import SynchronousBinary.Tsirelson.WeightedTriangle
import Mathlib.Analysis.Convex.KreinMilman

/-! Reduction to factors. The tracial state space carries the topology
of pointwise convergence on the C*-algebra. This avoids any separability
hypothesis on the input representation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Set TracialUltrapower
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def traces (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set (A → ℂ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧ (∀ (c : ℂ) x, f (c • x) = c * f x) ∧
    (∀ x y, f (x*y) = f (y*x)) ∧ ∀ x, 0 ≤ x → 0 ≤ f x}

omit [StarOrderedRing A] in
theorem trace_mem (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x)) :
    (fun a => τ a) ∈ traces A :=
  ⟨hτ,fun _ _ => map_add τ _ _,fun _ _ => map_smul τ _ _,ht,fun _ h => τ.map_nonneg h⟩

theorem positive_of_trace {f : A → ℂ} (hf : f ∈ traces A) :
    ∃ τ : A →ₚ[ℂ] ℂ, (fun a => τ a) = f := by
  let L : A →ₗ[ℂ] ℂ := {toFun := f, map_add' := hf.2.1, map_smul' := hf.2.2.1}
  exact ⟨PositiveLinearMap.mk₀ L hf.2.2.2.2,rfl⟩

omit [StarOrderedRing A] in
theorem traces_closed : IsClosed (traces A) := by
  simp only [traces, Complex.nonneg_iff, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  apply IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter fun x : A => isClosed_iInter fun y : A =>
    isClosed_eq (continuous_apply (x*y)) (continuous_apply (y*x)))
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply _))).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp (continuous_apply _)))

theorem traces_compact : IsCompact (traces A) := by
  obtain (hs|hn) := subsingleton_or_nontrivial A
  · have he : traces A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨τ,rfl⟩ := positive_of_trace hf
      have ho : τ 1 = 1 := hf.1
      rw [Subsingleton.elim (1:A) 0,map_zero] at ho
      exact zero_ne_one ho
    rw [he]
    exact isCompact_empty
  apply (isCompact_pi_infinite (fun a : A => isCompact_closedBall (0:ℂ) ‖a‖)).of_isClosed_subset
    traces_closed
  intro f hf
  obtain ⟨τ,rfl⟩ := positive_of_trace hf
  intro a
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    (norm_trace_le_traceTwoNorm τ hf.1 a).trans (traceTwoNorm_le τ hf.1 a)

omit [StarOrderedRing A] in
theorem traces_convex : Convex ℝ (traces A) := by
  rintro f ⟨hf,ha,hb,hc,hd⟩ g ⟨hg,hA,hB,hC,hD⟩ u v hu hv huv
  simp only [traces, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, ← Complex.coe_smul,
    smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hf,hg,mul_one,mul_one,← Complex.ofReal_add,huv,Complex.ofReal_one]
  · intro x y
    rw [ha,hA]
    ring
  · intro c x
    rw [hb,hB]
    ring
  · intro x y
    rw [hc,hC]
  · intro x hx
    exact add_nonneg (mul_nonneg (Complex.nonneg_iff.mpr ⟨hu,rfl⟩) (hd x hx))
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨hv,rfl⟩) (hD x hx))

/-- A closed convex condition on a tracial state need only be proved at
the extreme tracial states of the same algebra. -/
theorem traces_induction {S : Set (A → ℂ)} (hc : IsClosed S) (hv : Convex ℝ S)
    (h : (traces A).extremePoints ℝ ⊆ S) : traces A ⊆ S := by
  rw [← closure_convexHull_extremePoints traces_compact traces_convex]
  exact closure_minimal (convexHull_min h hv) hc

end SynchronousBinary.Tsirelson.Weighted.Horn
