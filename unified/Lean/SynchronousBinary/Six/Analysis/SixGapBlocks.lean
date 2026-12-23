import SynchronousBinary.Six.Analysis.SixTestedFrame
import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace
import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart

/-! A gapped diagonal block costs only quadratically in the off-diagonal
coupling for the trace of the positive part. These estimates hold even if the
other block has spectrum accumulating at zero. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open ProjectionDifference TracialPositivePart
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem effect_le_pospart (τ : A →ₚ[ℂ] ℂ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (x p : A)
    (sx : IsSelfAdjoint x) (p0 : 0≤p) (p1 : p≤1) : (τ (p*x)).re ≤ (τ x⁺).re := by
  have plus := (Complex.nonneg_iff.mp (trace_positive_product τ tr (1-p) x⁺ (sub_nonneg.mpr p1) (CFC.posPart_nonneg _))).1
  have minus := (Complex.nonneg_iff.mp (trace_positive_product τ tr p x⁻ p0 (CFC.negPart_nonneg _))).1
  rw [sub_mul,one_mul,map_sub,Complex.sub_re] at plus
  nth_rw 1 [← CFC.posPart_sub_negPart x sx]; rw [mul_sub,map_sub,Complex.sub_re]; linarith

lemma edge_square_bound {F z : A} (hf : IsStarProjection F) (fz : F*z=z) {d : ℝ} (hd : 0<d) :
    z+star z ≤ d • F + d⁻¹ • (star z*z) := by
  have zf : star z*F=star z := by simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star fz
  have h := smul_nonneg (inv_nonneg.mpr hd.le) (star_mul_self_nonneg (d • F-z))
  apply sub_nonneg.mp
  refine le_of_le_of_eq h ?_
  simp only [star_sub,star_smul,star_trivial,hf.isSelfAdjoint.star_eq,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,hf.isIdempotentElem.eq,fz,zf,smul_sub,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  match_scalars <;> field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

lemma compression_pos_trace_le (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (tr : ∀ a b,τ (a*b)=τ (b*a))
    (E X : M.toStarSubalgebra) (he : IsStarProjection E) (sx : IsSelfAdjoint X) :
    (τ (E*X*E)⁺).re ≤ (τ X⁺).re := by
  have self : IsSelfAdjoint (E*X*E) := by simp only [IsSelfAdjoint,star_mul,he.isSelfAdjoint.star_eq,sx.star_eq,mul_assoc]
  obtain ⟨Q,hq,hp,_⟩ := positive_part_trace_maximum M τ tr _ self
  have lo : 0 ≤ E*Q*E := by simpa only [he.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hq.nonneg E
  have hi : E*Q*E ≤ 1 := by
    have le := star_left_conjugate_le_conjugate hq.le_one E
    exact (by simpa only [he.isSelfAdjoint.star_eq,mul_one,he.isIdempotentElem.eq] using le : E*Q*E ≤ E).trans he.le_one
  rw [← hp,←mul_assoc, tr (Q*(E*X)) E]
  simpa only [mul_assoc] using effect_le_pospart τ tr X (E*Q*E) sx lo hi

/-- If the F block is ≤ -dF, replace L by its E compression with trace error at
most `‖FLE‖²/d`. The ambient trace is not renormalized on either corner. -/
theorem discard_negative_block (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (unit : τ 1=1) (tr : ∀ a b,τ (a*b)=τ (b*a)) (E F L : M.toStarSubalgebra)
    (he : IsStarProjection E) (hf : IsStarProjection F) (sum : E+F=1) (sl : IsSelfAdjoint L)
    {d : ℝ} (hd : 0<d) (gap : F*L*F ≤ (-d) • F) :
    0 ≤ (τ L⁺).re-(τ (E*L*E)⁺).re ∧ (τ L⁺).re-(τ (E*L*E)⁺).re ≤ ‖F*L*E‖^2/d := by
  let Z := F*L*E; let P := E*L*E
  have eZ : F*Z=Z := by change F*(F*L*E)=F*L*E; simp only [←mul_assoc,hf.isIdempotentElem.eq]
  have eq : L=P+F*L*F+(Z+star Z) := by
    calc _ = (E+F)*L*(E+F) := by rw [sum,one_mul,mul_one]
         _ = _ := by simp only [mul_add,add_mul,Z,P,star_mul,he.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq,sl.star_eq,mul_assoc]; abel
  have maj : L ≤ P+d⁻¹ • (star Z*Z) := by
    calc _ = _ := eq
         _ ≤ P+(-d) • F + (d • F + d⁻¹ • (star Z*Z)) := add_le_add (add_le_add le_rfl gap) (edge_square_bound hf eZ hd)
         _ = _ := by rw [neg_smul]; abel
  have saP : IsSelfAdjoint P := by simp only [P,IsSelfAdjoint,star_mul,sl.star_eq,he.isSelfAdjoint.star_eq,mul_assoc]
  have saY := saP.add ((IsSelfAdjoint.all d⁻¹).smul (star_mul_self_nonneg Z).isSelfAdjoint)
  have le := positive_part_trace_mono M τ tr _ _ sl saY maj
  have lip := positive_part_trace_sub_le M τ tr (P+d⁻¹ • (star Z*Z)) P saY saP
  rw [add_sub_cancel_left,unit,Complex.one_re,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),CStarRing.norm_star_mul_self] at lip
  refine ⟨sub_nonneg.mpr (compression_pos_trace_le M τ tr E L he sl),?_⟩
  change (τ L⁺).re-(τ P⁺).re ≤ ‖Z‖^2/d; rw [div_eq_inv_mul]; linarith only [le,lip]

/-- The strictly positive F block contributes its full trace, with the same
quadratic error. -/
theorem discard_positive_block (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (unit : τ 1=1) (tr : ∀ a b,τ (a*b)=τ (b*a)) (E F L : M.toStarSubalgebra)
    (he : IsStarProjection E) (hf : IsStarProjection F) (sum : E+F=1) (sl : IsSelfAdjoint L)
    {d : ℝ} (hd : 0<d) (gap : d • F ≤ F*L*F) :
    0 ≤ (τ L⁺).re-(τ (E*L*E)⁺).re-(τ (F*L*F)).re ∧
    (τ L⁺).re-(τ (E*L*E)⁺).re-(τ (F*L*F)).re ≤ ‖F*L*E‖^2/d := by
  have hneg := discard_negative_block M τ unit tr E F (-L) he hf sum sl.neg hd
    (by simpa only [mul_neg,neg_mul,neg_smul,neg_le_neg_iff] using gap : F*(-L)*F ≤ (-d) • F)
  simp only [mul_neg,neg_mul,CFC.posPart_neg,norm_neg] at hneg
  have saE : IsSelfAdjoint (E*L*E) := by simp only [IsSelfAdjoint,star_mul,sl.star_eq,he.isSelfAdjoint.star_eq,mul_assoc]
  have diagTrace : τ L=τ (E*L*E)+τ (F*L*F) := by
    rw [← projection_pairing_eq_compression τ tr E L he,← projection_pairing_eq_compression τ tr F L hf,
      ←map_add,←add_mul,sum,one_mul]
  have hp := congrArg (fun z => (τ z).re) (CFC.posPart_sub_negPart L sl)
  have he' := congrArg (fun z => (τ z).re) (CFC.posPart_sub_negPart (E*L*E) saE)
  simp only [map_sub,Complex.sub_re,diagTrace,Complex.add_re] at hp he'
  constructor <;> linarith only [hp,he',hneg.1,hneg.2]

end SynchronousBinary.Six.Front
