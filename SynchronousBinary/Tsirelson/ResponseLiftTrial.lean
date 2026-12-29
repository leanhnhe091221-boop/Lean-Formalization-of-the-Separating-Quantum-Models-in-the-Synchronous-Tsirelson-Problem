import SynchronousBinary.Tsirelson.ResponseLiftTangent
import SynchronousBinary.Tsirelson.ContrastEnergy

/-! Amplification of the physical tangent duality in (12.6). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open GlobalCritical
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {d : ℕ} {A B : Type*}

section Pack
variable [Ring A] [Algebra ℝ A] (b : Fin d → A)

def pack : (Fin d → Band.Mat d) →ₗ[ℝ] Mat A d where
  toFun x := ∑ k, tensor (x k) (b k)
  map_add' x y := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j k
    simp [add_smul]
  map_smul' r x := by
    change _ = r • _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j k
    simp [smul_smul]

lemma pack_mul (x : Fin d → Band.Mat d) (y : Band.Mat d) :
    pack b x * tensor y 1 = pack b (fun j => x j * y) := by
  change (∑ j, tensor (x j) (b j)) * _ = ∑ j, tensor (x j * y) (b j)
  simp [Finset.sum_mul,tensor_mul]

lemma mul_pack (y : Band.Mat d) (x : Fin d → Band.Mat d) :
    tensor y 1 * pack b x = pack b (fun j => y * x j) := by
  change _ * (∑ j, tensor (x j) (b j)) = ∑ j, tensor (y * x j) (b j)
  simp [Finset.mul_sum,tensor_mul]

lemma tensor_reflect (y : Band.Mat d) :
    1 - tensor y (1:A) - tensor y 1 = tensor (1-y-y) 1 := by
  ext i j
  by_cases h : i = j <;> simp [h,sub_smul]

lemma pack_commute (x : Fin d → Band.Mat d) (y : Band.Mat d)
    (h : ∀ j, Commute (x j) y) :
    Commute (pack b x) (tensor y 1) := by
  change _ * _ = _ * _
  rw [pack_mul,mul_pack]
  exact congrArg (pack b) (funext fun i => (h i).eq)

lemma pack_tangent (x : Fin d → Band.Mat d) (y : Band.Mat d)
    (h : ∀ j, y*x j + x j*y = x j) :
    tensor y 1 * pack b x + pack b x * tensor y 1 = pack b x := by
  rw [mul_pack,pack_mul,←map_add]
  exact congrArg (pack b) (funext h)

lemma pack_action (c : Moments (Fin 4)) (R G : Fin 4 → Band.Mat d)
    (w : Fin d → Fin 4 → Band.Mat d) (i : Fin 4) :
    action c (fun j => tensor (R j) (1:A)) (fun j => tensor (G j) (1:A))
      (fun j => pack b (fun k => w k j)) i =
      pack b (fun k => action c R G (w k) i) := by
  unfold action
  simp only [tensor_reflect,tensor_mul,one_mul,mul_pack,pack_mul,←map_smul,←map_sum,←map_add]
  apply congrArg (pack b)
  ext k : 1
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply]

end Pack

variable [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]
    (τ : B →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (D : GlobalCritical.Data)

include cyc in
theorem bilin_action (hs : ∀ i j, D.c i j = D.c j i) (R U V : Fin 4 → B) :
    D.bilin τ R U V = ∑ i, (τ (action D.c R (D.grad R) U i * V i)).re := by
  have h (G W Z : B) :
      τ (G*(W*Z+Z*W)) = τ ((G*W + W*G)*Z) := by
    rw [mul_add,add_mul,map_add,map_add,←mul_assoc,←mul_assoc G Z W,cyc (G*Z) W,
      mul_assoc W G Z]
  have he : (∑ i, ∑ j, D.c i j * (τ (U i * V j)).re) =
      ∑ i, ∑ j, D.c i j * (τ (U j * V i)).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  rw [GlobalCritical.Data.bilin,he,Finset.mul_sum,map_sum,Complex.re_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [action,add_mul,add_mul,map_add,map_add,Complex.add_re,Complex.add_re,h]
  rw [Finset.sum_mul (s:=Finset.univ) (f:=fun j => D.c i j • U j),map_sum,Complex.re_sum]
  simp only [smul_mul_assoc,GlobalCritical.Data.real_smul]

variable (p : B ≃⋆ₐ[ℂ] Mat A d)

omit [PartialOrder B] in
lemma map_action (c : Moments (Fin 4)) (R G w : Fin 4 → B) (i : Fin 4) :
    p (action c R G w i) = action c (p ∘ R) (p ∘ G) (p ∘ w) i := by
  simp only [action,map_add,map_mul,map_sub,map_one,map_sum,Function.comp_apply,
    ←Complex.coe_smul,map_smul]

omit [PartialOrder B] in
lemma map_action_pack {R W : Fin 4 → B} {r G : Fin 4 → Band.Mat d}
    {w : Fin d → Fin 4 → Band.Mat d} {b : Fin d → A}
    (hR : ∀ i, p (R i) = tensor (r i) 1) (hG : ∀ i, p (D.grad R i) = tensor (G i) 1)
    (hW : ∀ i, p (W i) = pack b (fun k => w k i)) (i : Fin 4) :
    p (action D.c R (D.grad R) W i) = pack b (fun k => action D.c r G (w k) i) := by
  rw [map_action,show p ∘ R = _ from funext hR,show p ∘ D.grad R = _ from funext hG,
    show p ∘ W = _ from funext hW,pack_action]

end SynchronousBinary.Tsirelson.Response.Lift
