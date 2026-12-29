import SynchronousBinary.Tsirelson.WordShiftRepresent
import SynchronousBinary.Tsirelson.WordRealJet
import SynchronousBinary.Tsirelson.FlowSectionSpeedLift

/-! At a single scale the coordinates needed for the comparison follow
from ordinary scalar matrix equalities and the uniform section bounds. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Physical Matrix ScalarTrace
open Six.Front.DoubleLimit (U)
open scoped Matrix.Norms.L2Operator ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Type} [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  (w : Rigid.Weights n) (V : Rigid.Mat n) (hv : Vᵀ * V = 1)

def gens : Generators (moving w V hv) := (Generator.generators w).rotate V hv

def coefficients (o : Option I ≃ Rigid.Site n) (a : Parameters) :=
  physicalKernel o ((gens w V hv).dK a)

def ratio (n : ℕ) (κ : ℝ) := κ / Fintype.card (Rigid.Site n)

lemma ratio_bound {κ : ℝ} (hk : 0 ≤ κ) (hu : κ ≤ 1) :
    |ratio n κ| ≤ 1 := by
  have hd : (1:ℝ) ≤ Fintype.card (Rigid.Site n) := by exact_mod_cast Fintype.card_pos
  unfold ratio
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (hu.trans hd)

def offsetParams (w : Rigid.Weights n) (a : Parameters) (t κ : ℝ) :=
  {a with b := w.b - t * ratio n κ}

lemma field_rotation (a : Parameters) :
    a.eval (moving w V hv).s = cplx (Vᵀ * a.eval (realS w) * V) := by
  have hs (i) : (moving w V hv).s i = Physical.Rotation.act V ((ofWeights w).s i) := rfl
  have e : a.eval (moving w V hv).s = Physical.Rotation.act V (a.eval (ofWeights w).s) := by
    simp only [Parameters.eval,Parameters.sumPair,Parameters.diffPair,hs,
      map_add,map_sub,Physical.Rotation.act_smul,Physical.Rotation.act_mul V hv]
  rw [e]
  change Physical.Rotation.act V (a.eval (fun i => cplx (realS w i))) = _
  rw [Word.Rotation.cplx_field,map_mul,map_mul]
  rfl

variable {w V hv} {a : Parameters} {o : Option I ≃ Rigid.Site n}
  {c f : I → ℝ} {κ t μ M ε H : ℝ}

structure DiagonalAt (w : Rigid.Weights n) (V : Rigid.Mat n) (o : Option I ≃ Rigid.Site n)
    (a : Parameters) (t μ : ℝ) (c f : I → ℝ) : Prop where
  weights : a.w = realW w
  diag : ∀ i j, (Vᵀ * a.eval (realS w) * V) (o i) (o j) =
    if i = j then μ + withRoot 0 c i + t/2 * withRoot 0 f i else 0

lemma DiagonalAt.eigen (d : DiagonalAt w V o a t μ c f) (hv : Vᵀ * V = 1)
    (τ : A →ₗ[ℝ] ℝ) :
    (spectralBlocks o τ).π (a.eval ((gens w V hv).frame A).s) =
      base (1:A) μ c + (t/2) • base 1 0 f := by
  rw [Generators.eval_eq,field_rotation]
  apply Matrix.ext
  intro i j
  change tensor (cplx _) (1:A) (o i) (o j) = _
  rw [tensor_apply,cplx_apply,d.diag,Complex.coe_smul,Matrix.add_apply,Matrix.smul_apply,
    base,base,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · rw [zero_add,add_smul,smul_smul]
  · simp

structure BoundedAt (w : Rigid.Weights n) (V : Rigid.Mat n) (hv : Vᵀ * V = 1)
    (a : Parameters) (M : ℝ) : Prop where
  one : 1 ≤ M
  parameters : a.Bounded M
  velocity : ∀ i, Physical.mass ((gens w V hv).speed i) * 2 ≤ M

theorem DiagonalAt.spectral (d : DiagonalAt w V o a t μ c f)
    (b : BoundedAt w V hv a M) (hk : 0 ≤ κ) (hu : κ ≤ 1)
    (τ : A →ₗ[ℝ] ℝ) :
    Spectral (spectralBlocks o τ) ((gens w V hv).frame A)
      (offsetParams w a t κ) M μ κ t (ratio n κ) c f (coefficients w V hv o a) := by
  let F := (gens w V hv).frame A
  refine ⟨d.weights.symm,rfl,?_,ratio_bound hk hu,?_,?_,centered_iff o τ κ,?_,?_⟩
  · exact ⟨b.parameters.w,b.parameters.a₂,b.parameters.a₁,b.parameters.u,
      b.parameters.v,b.parameters.z⟩
  · intro i
    exact (Rigid.sym_norm (F.star_s i) (F.sq_s i)).trans b.one
  · intro p hp i
    refine ((gens w V hv).direction_bound _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (center_bound hp (ratio_bound hk hu))
      (by unfold Physical.mass; positivity)).trans (b.velocity i)
  · exact d.eigen hv τ
  · intro p _
    change (spectralBlocks o τ).π (a.derivative F.s (direction F (center (ratio n κ) p))) = _
    unfold F
    rw [Generators.derivative_eq]
    exact amplified_kernel o τ _ ((gens w V hv).dK_one a) (Word.Rotation.dK_real w V hv a) _ _

end SynchronousBinary.Tsirelson.Word.Shift

