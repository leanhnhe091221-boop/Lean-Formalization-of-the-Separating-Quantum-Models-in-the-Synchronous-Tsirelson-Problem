import SynchronousBinary.Tsirelson.ResponseDaggerLift

/-! The response matrix obtained by solving the equation on the transversal
coincides with L H† Lᵀ on the real Hilbert space of four Hermitian velocities.
Here L observes the diagonal of the sum in the prescribed eigenbasis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Full
open MatrixAnalysis Matrix Band Phys
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {c : Edges} {r G : Fin 4 → Mat d}
    {w : Fin d → Fin 4 → Mat d} {g : Fin d → V d}

def liftReal (r w : Fin 4 → Mat d) (hs : ∀ i, (w i)ᵀ = w i)
    (hw : ∀ i, r i * w i + w i * r i = w i) :
    Tangent (complexify ∘ r) :=
  (show ↥(tangent (complexify ∘ r)) from ⟨complexify ∘ w,by
    intro i
    exact ⟨complexify_symm (hs i), by
      simp only [Function.comp_apply,←map_mul,←map_add,hw]⟩⟩)

theorem action_complexify (c : Edges) (r G w : Fin 4 → Mat d) (i : Fin 4) :
    Lift.action c (complexify ∘ r) (complexify ∘ G) (complexify ∘ w) i =
      complexify (Lift.action c r G w i) := by
  simp only [Lift.action,map_add,map_mul,map_sub,map_sum,map_one,
    complexify_smul,Function.comp_apply]

theorem liftReal_normal (h : Lift.Test c r G w g) (hs : ∀ k i, (w k i)ᵀ = w k i)
    (k : Fin d) :
    hessian c (complexify ∘ r) (complexify ∘ G) (liftReal r (w k) (hs k) (h.hw k)) =
      (observe (complexify ∘ r) (complexify ∘ Lift.probe g)).adjoint (unit k) := by
  apply normal_equation
  · intro i
    simp only [Function.comp_apply,←map_mul,h.hr]
  · intro i
    change Commute (Lift.action c (complexify ∘ r) (complexify ∘ G) (complexify ∘ w k) i -
        complexify (Lift.probe g k)) (complexify (r i))
    rw [action_complexify,←map_sub]
    exact (h.commutes k i).map complexify

theorem liftReal_observe {x : V d} (r w : Fin 4 → Mat d) (hs : ∀ i, (w i)ᵀ = w i)
    (hw : ∀ i, r i * w i + w i * r i = w i) (hx : ∑ i, w i = x.val) (i : Fin d) :
    observe (complexify ∘ r) (complexify ∘ Lift.probe g) (liftReal r w hs hw) i =
      dual d (g i) x := by
  rw [observe_apply]
  change (trace (complexify (Lift.probe g i) * ∑ j, complexify (w j))).re = _
  rw [←map_sum,hx,←map_mul,complexify_trace,Lift.probe,add_mul,smul_mul_assoc,one_mul,
    trace_add,trace_smul,traceless,smul_zero,add_zero,dual_apply]

/-- The operator in the actual ambient projection tangent coordinates. -/
def fullResponse (c : Edges) (R G : Tuple d) (E : Fin d → CMatrix d) : Data d :=
  let L := observe R E
  let H := hessian c R G
  fun i j => (L.comp ((dagger H).comp L.adjoint)) (unit j) i

theorem response_of_test (hc : ∀ i j, c i j = c j i) (h : Lift.Test c r G w g)
    (hs : ∀ k i, (w k i)ᵀ = w k i) (A : V d →L[ℝ] V d)
    (hw : ∀ k, ∑ i, w k i = (riesz A g k).val) :
    response A g = fullResponse c (complexify ∘ r) (complexify ∘ G)
      (complexify ∘ Lift.probe g) := by
  let W := fun k => liftReal r (w k) (hs k) (h.hw k)
  have hh := hessian_symm hc (complexify ∘ r) (complexify ∘ G)
  have he (k) := dagger_column hh W (liftReal_normal h hs) k
  funext i j
  unfold fullResponse
  dsimp only
  rw [he]
  exact (liftReal_observe r (w j) (hs j) (h.hw j) (hw j) i).symm

/-- Two arbitrary choices of transversal coordinates give the same
interaction matrix at the same physical point. -/
theorem test_independent (hc : ∀ i j, c i j = c j i) (h : Lift.Test c r G w g)
    (hs : ∀ k i, (w k i)ᵀ = w k i) (A : V d →L[ℝ] V d)
    (hw : ∀ k, ∑ i, w k i = (riesz A g k).val)
    {w' : Fin d → Fin 4 → Mat d} (h' : Lift.Test c r G w' g)
    (hs' : ∀ k i, (w' k i)ᵀ = w' k i) (A' : V d →L[ℝ] V d)
    (hw' : ∀ k, ∑ i, w' k i = (riesz A' g k).val) :
    response A g = response A' g :=
  (response_of_test hc h hs A hw).trans (response_of_test hc h' hs' A' hw').symm

end SynchronousBinary.Tsirelson.Response.Full
