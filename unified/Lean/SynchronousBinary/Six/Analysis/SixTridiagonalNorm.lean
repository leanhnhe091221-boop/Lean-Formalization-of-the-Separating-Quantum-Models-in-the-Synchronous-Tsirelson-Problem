import SynchronousBinary.Six.Analysis.SixChartRates

/-! Norm estimates for intervals, independent of the number of sites.
A unilateral shift with contraction coefficients has norm at most one;
the proof works in the C*-matrix algebra over any coefficient algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Matrix Finset Real
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

def diag {K : Type} [Fintype K] [DecidableEq K] : (K→A) →⋆ₐ[ℂ] Block K A := {
  toFun f := block (Matrix.diagonal f)
  map_zero' := by change block (Matrix.diagonal (fun _ : K=>(0:A)))=block 0; rw [Matrix.diagonal_zero]
  map_one' := by change block (Matrix.diagonal (fun _=>1))=block 1; rw [Matrix.diagonal_one]
  map_add' f g := by change block (Matrix.diagonal (f+g))=_; change block (Matrix.diagonal (f+g))=block (Matrix.diagonal f+Matrix.diagonal g); rw [Matrix.diagonal_add]; rfl
  map_mul' f g := by change block (Matrix.diagonal (f*g))=block (Matrix.diagonal f*Matrix.diagonal g); rw [Matrix.diagonal_mul_diagonal]; rfl
  map_star' f := by change block (Matrix.diagonal (star f))=block ((Matrix.diagonal f)ᴴ); rw [Matrix.diagonal_conjTranspose]
  commutes' c := by change block (Matrix.diagonal (fun _=>algebraMap ℂ A c))=algebraMap ℂ _ c; rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]; apply CStarMatrix.ext; intro i j; change (if i=j then c • (1:A) else 0)=c • (if i=j then 1 else 0); split_ifs <;> simp }

lemma diag_norm_le {K : Type} [Fintype K] [DecidableEq K] (f : K→A) {E : ℝ} (E0 : 0≤E) (cap : ∀ i,‖f i‖≤E) : ‖block (Matrix.diagonal f)‖≤E :=
  (show ‖diag f‖≤‖f‖ from NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le diag f)).trans ((pi_norm_le_iff_of_nonneg E0).mpr cap)

lemma upper_norm_le [NeZero m] (f : Fin m→A) {E : ℝ} (E0 : 0≤E) (cap : ∀ i,‖f i‖≤E) : ‖block (upper f)‖≤E := by
  have e : block (upper f)=scalarAmp A m (Walls.up m) * block (Matrix.diagonal f) := by
    apply CStarMatrix.ext; intro i j; change (if i.val+1=j.val then f j else 0)=((Walls.up m).map (algebraMap ℂ A)*Matrix.diagonal f) i j
    rw [Matrix.mul_diagonal,Matrix.map_apply,Walls.up]; split_ifs <;> simp
  have bound : ‖scalarAmp A m (Walls.up m)‖≤1 := (NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le (scalarAmp A m) _)).trans (up_norm_le m)
  rw [e]; exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) bound).trans (diag_norm_le f E0 cap))

end SynchronousBinary.Six.Path.BlockTrace
