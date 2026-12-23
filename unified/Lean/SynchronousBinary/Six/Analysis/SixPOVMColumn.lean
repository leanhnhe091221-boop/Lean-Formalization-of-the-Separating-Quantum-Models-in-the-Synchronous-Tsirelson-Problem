import SynchronousBinary.Six.Analysis.SixTwoPoles
import SynchronousBinary.Shared.Projections.POVMProjectionBlocks
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! The two-copy Naimark column used in the six-question obstruction. We reuse the
existing square-root column on the duplicated POVM; using the *normalized* trace
of the doubled matrix algebra is essential here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder
open Matrix MatrixSpectral
variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def realPartTrace {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : V →ₗ[ℂ] ℂ) : V →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (ρ.restrictScalars ℝ)

def ampTrace (ρ : A →ₚ[ℂ] ℂ) : Matrix J J A →ₗ[ℝ] ℝ :=
  (Fintype.card J : ℝ)⁻¹ • realPartTrace (matrixTrace ρ)

omit [DecidableEq J] [StarOrderedRing A] in
theorem ampTrace_cyclic (ρ : A →ₚ[ℂ] ℂ) (hρ : ∀ a b, ρ (a*b) = ρ (b*a))
    (x y : Matrix J J A) : ampTrace ρ (x*y) = ampTrace ρ (y*x) := by
  change _ * (∑ i, ρ ((x*y) i i)).re = _ * (∑ i, ρ ((y*x) i i)).re
  exact congrArg (fun z : ℂ => (Fintype.card J : ℝ)⁻¹ * z.re) (amplified_trace_cyclic ρ.toLinearMap.toAddMonoidHom hρ x y)

/-- Scalar diagonal inside an amplification of the source algebra. -/
def diagHom : (J → ℝ) →ₐ[ℝ] Matrix J J A :=
  (Matrix.diagonalAlgHom ℝ).comp ((Algebra.ofId ℝ A).compLeft J)

omit [PartialOrder A] [StarOrderedRing A] in
theorem diagHom_atom (j : J) : diagHom (A := A) (atom j) = Matrix.single j j 1 := by
  ext k l
  change (if k = l then algebraMap ℝ A (atom j k) else 0) = _
  by_cases hk : k = j <;> by_cases hl : l = j <;> by_cases hkl : k = l <;>
    simp_all [Matrix.single, atom] <;> grind

def untag : I ⊕ I → I := Sum.elim id id

def halfEffects (S : I → A) (k : I ⊕ I) : A := (2 : ℝ)⁻¹ • S (untag k)

omit [Fintype I] [DecidableEq I] in
theorem halfEffects_nonneg (S : I → A) (h : ∀ i, 0 ≤ S i) (k : I ⊕ I) : 0 ≤ halfEffects S k := by
  rw [halfEffects, ← Complex.coe_smul]
  exact smul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩) (h _)

omit [DecidableEq I] [PartialOrder A] [StarOrderedRing A] in
theorem halfEffects_sum (S : I → A) (hs : ∑ i, S i = 1) : ∑ k, halfEffects S k = 1 := by
  simp only [Fintype.sum_sum_type, halfEffects, untag, Sum.elim_inl, Sum.elim_inr, id_eq,
    ← Finset.smul_sum, hs]
  rw [smul_add]
  rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]

def columnProjection (S : I → A) : Matrix (I ⊕ I) (I ⊕ I) A := povmBlockProjection (halfEffects S)

omit [DecidableEq I] in
theorem columnProjection_proj (S : I → A) (hp : ∀ i, 0 ≤ S i) (hs : ∑ i, S i = 1) :
    IsStarProjection (columnProjection S) :=
  povmBlockProjection_isProjection _ (halfEffects_nonneg _ hp) (halfEffects_sum _ hs)

omit [DecidableEq I] in
theorem columnProjection_mass (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1 = 1) (S : I → A)
    (hp : ∀ i, 0 ≤ S i) (hs : ∑ i, S i = 1) :
    ampTrace ρ (columnProjection S) = (Fintype.card (I ⊕ I) : ℝ)⁻¹ := by
  change _ * (∑ k, ρ (povmBlockProjection (halfEffects S) k k)).re = _
  rw [povmBlockProjection_trace ρ hρ _ (halfEffects_nonneg _ hp) (halfEffects_sum _ hs)]
  simp

/-- Each of the four (left/right) pairings is one quarter of the original
POVM pairing times the ambient mass of the column projection. -/
theorem columnProjection_pair (ρ : A →ₚ[ℂ] ℂ) (hρ : ∀ a b, ρ (a*b) = ρ (b*a))
    (S : I → A) (hp : ∀ i, 0 ≤ S i) (hs : ∑ i, S i = 1) (k l : I ⊕ I) :
    blockPair (ampTrace ρ) (columnProjection S) (diagHom (atom k)) (diagHom (atom l)) =
      (Fintype.card (I ⊕ I) : ℝ)⁻¹ * ((ρ (S (untag k)*S (untag l))).re / 4) := by
  let C := columnProjection S
  have hstar : Cᴴ = C := (columnProjection_proj S hp hs).isSelfAdjoint
  have hkl : star (C k l) = C l k := congrFun (congrFun hstar l) k
  rw [blockPair, diagHom_atom, diagHom_atom]
  change _ * (∑ n, ρ (((single k k 1 * C * single l l 1 * C) : Matrix _ _ A) n n)).re = _
  have hv : (∑ n, ρ (((single k k 1 * C * single l l 1 * C) : Matrix _ _ A) n n)) = ρ (C k l*C l k) :=
    coordinate_trace_pairing ρ.toLinearMap.toAddMonoidHom C k l
  rw [hv, hρ, ← hkl]
  rw [show ρ (star (C k l)*C k l) = ρ (halfEffects S k * halfEffects S l) from
    povmBlockProjection_pairing ρ hρ _ (halfEffects_nonneg _ hp) k l]
  simp only [halfEffects, ← Complex.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end SynchronousBinary.Six
