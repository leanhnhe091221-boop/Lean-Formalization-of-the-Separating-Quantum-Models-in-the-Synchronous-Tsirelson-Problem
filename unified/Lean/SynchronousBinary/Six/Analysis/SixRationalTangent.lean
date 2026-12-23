import SynchronousBinary.Six.Analysis.SixTangentPencils
import SynchronousBinary.Six.Analysis.SixConvexLaws
import SynchronousBinary.Six.Pencils.SixPencilObstruction
import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Three real poles, fixed at `-1, 0, 1`. This is the implication from the
simultaneous tangent comparisons to full pencil laws in the final section of
the manuscript. Comparisons are required only away from the poles. -/
noncomputable section
namespace SynchronousBinary.Six
open Set
open scoped ComplexOrder
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def rationalCurve (a b c : A) (t : ℝ) := lin3 a c b (t+1)⁻¹ t⁻¹ (t-1)⁻¹

def rationalTangent (a b c : A) (t : ℝ) := lin3 a c b (-(t+1)⁻¹^2) (-t⁻¹^2) (-(t-1)⁻¹^2)

def Regular (t : ℝ) := t ≠ -1 ∧ t ≠ 0 ∧ t ≠ 1

private theorem extend_regular {P : ℝ → Prop} (hs : IsClosed {t | P t})
    (h : ∀ t, Regular t → P t) (t : ℝ) : P t := by
  have dense := (((Set.finite_singleton (1:ℝ)).insert 0).insert (-1)).countable.dense_compl ℝ
  apply closure_minimal (t := {t | P t}) _ hs (dense t)
  intro z hz
  exact h z (by simpa [Regular, not_or] using hz)

private def den (t : ℝ) := (t+1)*t*(t-1)
private def dden (t : ℝ) := 3*t^2-1

omit [PartialOrder A] [StarOrderedRing A] in
private theorem clear_poles (a b c : A) (t : ℝ) (ht : Regular t) :
    curve (-c) (b-a) (a+c+b) t = den t • rationalCurve a b c t ∧
    tangent (b-a) (a+c+b) t = dden t • rationalCurve a b c t + den t • rationalTangent a b c t := by
  have h₀ := ht.2.1
  have h₁ : t+1 ≠ 0 := by have := ht.1; contrapose! this; linarith
  have h₂ : t-1 ≠ 0 := sub_ne_zero.mpr ht.2.2
  unfold curve tangent lin3 rationalCurve rationalTangent lin3 den dden
  constructor <;> match_scalars <;> field_simp [h₀, h₁, h₂] <;> ring

/-- The two outputs of the simultaneous comparison on the three-pole pencil.
The target lives in one algebra, and the positive outer residues are not assumed
to have zero product. -/
def RationalTangentData (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (a b c : A) (a' b' c' : B) : Prop :=
  ∀ t : ℝ, Regular t →
    τ ((rationalCurve a b c t)^2) = σ ((rationalCurve a' b' c' t)^2) ∧
    ∀ u v : ℝ, ConvexLawLE τ σ (u • rationalCurve a b c t + v • rationalTangent a b c t)
      (u • rationalCurve a' b' c' t + v • rationalTangent a' b' c' t)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem at_outer (a b c : A) :
    curve (-c) (b-a) (a+c+b) (-1) = (2:ℝ) • a ∧
    curve (-c) (b-a) (a+c+b) 1 = (2:ℝ) • b := by
  unfold curve lin3
  constructor <;> module

omit [PartialOrder A] [StarOrderedRing A] in
private theorem tan_sa (x y z : A) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hz : IsSelfAdjoint z)
    (t u v : ℝ) : IsSelfAdjoint (u • curve x y z t + v • tangent y z t) :=
  ((IsSelfAdjoint.all u).smul <| (((IsSelfAdjoint.all (1:ℝ)).smul hx).add
    ((IsSelfAdjoint.all t).smul hy)).add ((IsSelfAdjoint.all _).smul hz)).add
    ((IsSelfAdjoint.all v).smul <| hy.add ((IsSelfAdjoint.all _).smul hz))

theorem rational_tangent_data_implies_pencil_laws (ρ : A →ₚ[ℂ] ℂ) (ν : B →ₚ[ℂ] ℂ)
    (hρ : ∀ x y, ρ (x*y) = ρ (y*x)) (hν : ∀ x y, ν (x*y) = ν (y*x))
    (a b c : A) (a' b' c' : B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : IsSelfAdjoint c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : IsSelfAdjoint c') (hab : a*b = 0)
    (h : RationalTangentData (realPartTrace ρ.toLinearMap) (realPartTrace ν.toLinearMap) a b c a' b' c') :
    PencilLaws (realPartTrace ρ.toLinearMap) (realPartTrace ν.toLinearMap) a b c a' b' c' := by
  let τ := realPartTrace ρ.toLinearMap
  let σ := realPartTrace ν.toLinearMap
  have T : Continuous τ := Complex.continuous_re.comp (map_continuous ρ)
  have V : Continuous σ := Complex.continuous_re.comp (map_continuous ν)
  let Q := curve (-c) (b-a) (a+c+b)
  let Q' := curve (-c') (b'-a') (a'+c'+b')
  let D := tangent (b-a) (a+c+b)
  let D' := tangent (b'-a') (a'+c'+b')
  have CQ : Continuous Q := by unfold Q curve lin3; fun_prop
  have CQ' : Continuous Q' := by unfold Q' curve lin3; fun_prop
  have CD : Continuous D := by unfold D tangent; fun_prop
  have CD' : Continuous D' := by unfold D' tangent; fun_prop
  have sa := tan_sa (-c) (b-a) (a+c+b) hc.neg (hb.isSelfAdjoint.sub ha.isSelfAdjoint)
    ((ha.isSelfAdjoint.add hc).add hb.isSelfAdjoint)
  have sa' := tan_sa (-c') (b'-a') (a'+c'+b') hc'.neg (hb'.isSelfAdjoint.sub ha'.isSelfAdjoint)
    ((ha'.isSelfAdjoint.add hc').add hb'.isSelfAdjoint)
  have line (t : ℝ) (ht : Regular t) (u v : ℝ) :
      ConvexLawLE τ σ (u • Q t + v • D t) (u • Q' t + v • D' t) := by
    have H := (h t ht).2 (u*den t + v*dden t) (v*den t)
    dsimp only [Q, D, Q', D']
    rw [(clear_poles a b c t ht).1, (clear_poles a b c t ht).2,
      (clear_poles a' b' c' t ht).1, (clear_poles a' b' c' t ht).2]
    simpa only [add_smul, mul_smul, smul_add, add_assoc] using H
  have curve2 (t : ℝ) : τ ((Q t)^2) = σ ((Q' t)^2) := by
    apply extend_regular (P := fun t => τ ((Q t)^2) = σ ((Q' t)^2))
      (isClosed_eq (T.comp (CQ.pow 2)) (V.comp (CQ'.pow 2))) _ t
    intro s hs
    dsimp only [Q, Q']
    rw [(clear_poles a b c s hs).1, (clear_poles a' b' c' s hs).1]
    have E : τ ((rationalCurve a b c s)^2) = σ ((rationalCurve a' b' c' s)^2) := (h s hs).1
    simp only [smul_pow, map_smul, E]
  have D2 (t : ℝ) : τ ((D t)^2) ≤ σ ((D' t)^2) := by
    apply extend_regular (P := fun t => τ ((D t)^2) ≤ σ ((D' t)^2))
      (isClosed_le (T.comp (CD.pow 2)) (V.comp (CD'.pow 2))) _ t
    intro s hs
    simpa only [zero_smul, one_smul, zero_add] using (line s hs 0 1).second (sa s 0 1) (sa' s 0 1)
  have lower : τ (Q (-1)*Q 1) ≤ σ (Q' (-1)*Q' 1) := by
    have hp := (Complex.nonneg_iff.mp (ProjectionDifference.trace_positive_product ν hν a' b' ha' hb')).1
    change 0 ≤ σ (a'*b') at hp
    simp only [Q, Q', (at_outer a b c).1, (at_outer a b c).2, (at_outer a' b' c').1,
      (at_outer a' b' c').2, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, hab, map_zero]
    linarith
  have full2 := three_pole_second_moments τ σ (fun x y => congrArg Complex.re (hρ x y))
    (fun x y => congrArg Complex.re (hν x y)) _ _ _ _ _ _ curve2
    (by simpa [D, D', tangent, sq] using D2 0) lower
  have tang (u v t : ℝ) : SameMoments τ σ (u • Q t + v • D t) (u • Q' t + v • D' t) := by
    intro k
    have f : Continuous (fun s => τ ((u • Q s + v • D s)^k)) := by fun_prop
    have g : Continuous (fun s => σ ((u • Q' s + v • D' s)^k)) := by fun_prop
    apply extend_regular (P := fun s => τ ((u • Q s + v • D s)^k) = σ ((u • Q' s + v • D' s)^k))
      (isClosed_eq f g) _ t
    intro s hs
    apply (line s hs u v).sameMoments_of_second (sa s u v) (sa' s u v) _ k
    dsimp only [Q, Q', D, D']
    rw [tangent_coordinates, tangent_coordinates]
    apply full2
  have law := tangent_planes_determine_moments _ _ _ _ _ _ tang
  intro u v s
  have L := law ((u+v)/2-s) ((v-u)/2) ((u+v)/2)
  convert L using 2 <;> unfold lin3 <;> module

/-- A single set of matrix-ultraproduct residues must serve *every* regular `t`
and *every* tangent test. The middle residue must be a projection. -/
def MatrixTangentRealizable {D : Type*} [CStarAlgebra D]
    (τ : D →ₗ[ℝ] ℝ) (a b c : D) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.atTop ∧
    ∃ x y z : MatrixAnalysis.MatrixFiniteOperatorAlgebra d hd U,
      0 ≤ x ∧ 0 ≤ y ∧ IsStarProjection z ∧
      RationalTangentData τ (realPartTrace (MatrixAnalysis.matrixFinitePositiveTrace d hd U).toLinearMap)
        a b c x y z

theorem exists_obstructed_tangent_data : ∃ M : FiniteModel, ∃ a b c : M.algebra.toStarSubalgebra,
    0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧
    IsStarProjection c ∧ ¬ MatrixTangentRealizable (realPartTrace M.trace.toLinearMap) a b c := by
  obtain ⟨M, a, b, c, ha, hb, hab, hfa, hfb, hc, obstruction⟩ := exists_obstructed_pencil
  refine ⟨M, a, b, c, ha, hb, hab, hfa, hfb, hc, ?_⟩
  rintro ⟨d, hd, U, hU, x, y, z, hx, hy, hz, data⟩
  exact obstruction ⟨d, hd, U, hU, x, y, z, hx.isSelfAdjoint, hy.isSelfAdjoint, hz.isSelfAdjoint,
    rational_tangent_data_implies_pencil_laws M.trace (MatrixAnalysis.matrixFinitePositiveTrace d hd U)
      M.cyclic (MatrixAnalysis.matrixFiniteTrace_mul_comm d hd U) a b c x y z ha hb hc.isSelfAdjoint
      hx hy hz.isSelfAdjoint hab data⟩

end SynchronousBinary.Six
