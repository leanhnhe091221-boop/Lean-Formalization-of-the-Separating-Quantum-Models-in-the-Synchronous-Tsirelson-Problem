import SynchronousBinary.Eight.Clocks.ClockColumnRangeRigidity
import SynchronousBinary.Eight.Clocks.ClockCornerGap

/-! The clock endpoint conclusion from its column, gap, and trace identities.
The corner inverse and the contraction bound are proved, not supplied. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem clock_column_endpoint (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E F X V q B Z : A) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F)
    (hq : IsStarProjection q) (hB : IsStarProjection B) (hZ : IsStarProjection Z)
    (hBE : B≤E) (hZq : Z≤q) (hZB : (q-Z)*B=0)
    (hqC : q*(E+F)=pairColumn E X V*star (pairColumn E X V))
    (r : ℝ) (hr : 1<r) (hgap : X+r • B≤(2:ℝ) • E)
    (d : ℂ) (htZ : τ Z=τ B+d) (hwZ : τ (Z*(X+V*X*star V))=τ (B*X)+d) :
    Commute B X ∧ ∃ R : A, IsStarProjection R ∧
      Z=pairColumn E X V*B*star (pairColumn E X V)+R ∧
      (pairColumn E X V*B*star (pairColumn E X V))*R=0 ∧
      τ R=d ∧ (V*X*star V)*R=R := by
  have hVE : V*E=V := by rw [←hVi]; exact triple_of_initial_projection V (hVi.symm ▸ hE)
  have hN : V*X*star V≤F := by
    calc
      _≤V*E*star V := star_right_conjugate_le_conjugate hXE V
      _=F := by rw [hVE,hVf]
  have hFE : F*E=0 := by
    simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hEFp : IsStarProjection (E+F) := by
    constructor
    · show (E+F)*(E+F)=E+F
      noncomm_ring [hE.isIdempotentElem.eq,hF.isIdempotentElem.eq,hEF,hFE]
    · exact hE.isSelfAdjoint.add hF.isSelfAdjoint
  have hL : X+V*X*star V≤1 := (add_le_add hXE hN).trans hEFp.le_one
  have hu := ProjectionCorner.clock_corner_isUnit E X B hE hB hBE r hr hgap
  exact column_range_rigidity τ htr hf E F X V q B Z hE hF hEF hX hXE hVi hVf
    hq hB hZ hBE hZq hZB hqC hL hu d htZ hwZ

theorem clock_column_spectral_endpoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E F X V q B Z : M.toStarSubalgebra) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F)
    (hq : IsStarProjection q) (hB : IsStarProjection B) (hZ : IsStarProjection Z)
    (hBE : B≤E) (hZq : Z≤q) (hZB : (q-Z)*B=0)
    (hqC : q*(E+F)=pairColumn E X V*star (pairColumn E X V))
    (r : ℝ) (hr : 1<r) (hgap : X+r • B≤(2:ℝ) • E)
    (d : ℂ) (htZ : τ Z=τ B+d) (hwZ : τ (Z*(X+V*X*star V))=τ (B*X)+d) :
    Commute B X ∧ ∃ R : M.toStarSubalgebra, IsStarProjection R ∧
      Z=pairColumn E X V*B*star (pairColumn E X V)+R ∧
      (pairColumn E X V*B*star (pairColumn E X V))*R=0 ∧
      τ R=d ∧ R≤1-VonNeumannOrder.support M (1-V*X*star V) := by
  obtain ⟨hc,R,hR,hZR,horth,htR,hNR⟩ := clock_column_endpoint τ htr hf E F X V q B Z
    hE hF hEF hX hXE hVi hVf hq hB hZ hBE hZq hZB hqC r hr hgap d htZ hwZ
  have hN : IsSelfAdjoint (V*X*star V) := by
    simp only [IsSelfAdjoint,star_mul,star_star,hX.isSelfAdjoint.star_eq,mul_assoc]
  obtain ⟨hK,hchar⟩ := VonNeumannOrder.eigen_one_projection M (V*X*star V) hN
  exact ⟨hc,R,hR,hZR,horth,htR,(hR.le_iff_mul_eq_right hK).mpr ((hchar R).mp hNR)⟩

end SynchronousBinary.ProjectionDifference
