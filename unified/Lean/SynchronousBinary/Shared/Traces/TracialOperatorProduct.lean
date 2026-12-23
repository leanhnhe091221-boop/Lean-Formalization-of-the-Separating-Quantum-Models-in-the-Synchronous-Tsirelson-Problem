import SynchronousBinary.Shared.Traces.TracialBoundedSequences
import Mathlib.Analysis.CStarAlgebra.lpSpace

/- Generalized from the corresponding MatrixTrace*, MatrixWOT*, MatrixFinite*,
   MatrixOperatorProduct, MatrixNormControlledRepresentatives and MatrixBoundedTraceBall
   proofs in this project, adapted from
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   revision 216c052eafb48cc89ef2c7d7061800b18962d72c (ThomGame/Analysis).
   Uses actual C-star bounded sequences and their proved trace-null quotient. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.TracialUltrapower
open Filter
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)
variable [Nontrivial A]
open scoped ENNReal

def OperatorProduct (ι A : Type*) [CStarAlgebra A] : Type _ := lp (fun _ : ι => A) ∞

instance operatorProductCStarAlgebra : CStarAlgebra (OperatorProduct ι A) := by
  let : CStarAlgebra (lp (fun _ : ι => A) ∞) := {}
  exact inferInstanceAs (CStarAlgebra (lp (fun _ : ι => A) ∞))

instance operatorProductCoeFun : CoeFun (OperatorProduct ι A) (fun _ => ι → A) where
  coe a := (show lp (fun _ : ι => A) ∞ from a)

theorem operatorProduct_apply_norm_le (a : OperatorProduct ι A) (i : ι) : ‖a i‖≤‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a i

def operatorProductEquiv : OperatorProduct ι A ≃⋆ₐ[ℂ] BoundedSequence ι A where
  toFun a := ⟨fun i => a i,‖a‖,norm_nonneg _,operatorProduct_apply_norm_le a⟩
  invFun a := ⟨a.val,memℓp_infty <| by
    obtain ⟨C,_,ha⟩ := BoundedSequence.bound a
    exact ⟨C,by rintro _ ⟨i,rfl⟩;exact ha i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl



open Filter

end SynchronousBinary.TracialUltrapower
