import SynchronousBinary.Eight.Clocks.ClockIntervalEstimates
import SynchronousBinary.Shared.Projections.ProjectionTraceBounds

/-! The tracial leakage estimate used in Lemma eight-seven.
The trace lives on an actual star subalgebra of the represented operators.
Existence of the same-trace supported replacement remains a separate obligation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockInterval
open ClockCoordinates
open scoped ComplexOrder
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma projection_of_coe (S : StarSubalgebra ℂ (Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H))
    (R : S) (hR : IsStarProjection (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)) :
    IsStarProjection R := by
  constructor
  · apply Subtype.ext
    exact hR.isIdempotentElem.eq
  · apply Subtype.ext
    exact hR.isSelfAdjoint.star_eq

lemma partition_supported_clock_zero (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (S : StarSubalgebra ℂ (Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H))
    (Q₀ D G : S)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hs : D*G=G) : Q₀*G=0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  have hv := congrArg (fun R : S => (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u) hs
  change (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
    ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)=_ at hv
  rw [hD] at hv
  change (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
    ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)=0
  rw [hQ₀,← hv]
  exact ClockSubspace.embedding_kernel P.label x hx hx1 _

/-- Matching first-seven moments force kernel support and the quantitative leakage bound.
This theorem does not assume the leakage estimate or a supported rounded projection. -/
theorem matched_projection_leakage (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (a b : ℝ) (hb : 0 < b) (hstart : ∀ j, 1-x (P.first j) ≤ a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b ≤ 1-x i)
    (S : StarSubalgebra ℂ (Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ R T, τ (R*T)=τ (T*R))
    (hfaith : ∀ R, τ (star R*R)=0 → R=0)
    (Q₀ Q₁ D Gstar G : S)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hGstar : IsStarProjection Gstar) (hG : IsStarProjection G)
    (hsupport : D*Gstar=Gstar) (htrace : τ Gstar=1)
    (hmatch₀ : τ (Q₀*G)=τ (Q₀*Gstar)) (hmatch₁ : τ (Q₁*G)=τ (Q₁*Gstar))
    (hdiag : τ G=τ Gstar) :
    Q₀*G=0 ∧ τ G=1 ∧ 0 ≤ (τ ((1-D)*G)).re ∧
    (τ ((1-D)*G)).re ≤ (4*(n+1:ℝ)^2/b)*(τ (Q₁*G)).re ∧
    (τ (Q₁*G)).re ≤ 2*a ∧ (τ ((1-D)*G)).re ≤ 8*a*(n+1:ℝ)^2/b ∧
    (∀ G' : S, IsStarProjection G' → τ G'=1 → G'*G=D*G →
      (Real.sqrt (τ (star (G-G')*(G-G'))).re)^2=2*(τ ((1-D)*G)).re ∧
      (Real.sqrt (τ (star (G-G')*(G-G'))).re)^2 ≤ 16*a*(n+1:ℝ)^2/b) := by
  have hq₀ : IsStarProjection Q₀ := projection_of_coe S Q₀ (hQ₀ ▸ q_isStarProjection x hx hx1 _)
  have hq₁ : IsStarProjection Q₁ := projection_of_coe S Q₁ (hQ₁ ▸ q_isStarProjection x hx hx1 _)
  have hd : IsStarProjection D := projection_of_coe S D (hD ▸
    ClockSubspace.projection_isStarProjection P.label P.surjective x hx hx1)
  have hzstar := partition_supported_clock_zero P x hx hx1 S Q₀ D Gstar hQ₀ hD hsupport
  have hz : Q₀*G=0 := OperatorTrace.projection_pair_zero_of_faithful τ.toLinearMap.toAddMonoidHom htr
    hfaith Q₀ G hq₀ hG (by change τ (Q₀*G)=0; rw [hmatch₀,hzstar,map_zero])
  have hi := interval_estimates (H := H) P x hx hx1 a b hb hstart hinterior
  have hupper : (τ (Q₁*G)).re ≤ 2*a := by
    rw [hmatch₁]
    have ht := OperatorTrace.projection_range_trace_bound S τ htr Q₁ Gstar hq₁ hGstar (2*a) (fun u => by
      rw [hQ₁]
      apply hi.2.1
      have he := congrArg (fun R : S => (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u) hsupport
      change (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
        ((Gstar : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)=_ at he
      rwa [hD] at he)
    simpa only [htrace,Complex.one_re,mul_one] using ht
  have hleak : (τ ((1-D)*G)).re ≤ (4*(n+1:ℝ)^2/b)*(τ (Q₁*G)).re := by
    apply OperatorTrace.projection_pair_trace_bound S τ htr (1-D) Q₁ G hd.one_sub hq₁ hG
    intro u
    change ‖(G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u-
      (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
        ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)‖^2 ≤ _
    rw [hD,hQ₁]
    apply hi.2.2
    have he := congrArg (fun R : S => (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u) hz
    change (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
      ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)=0 at he
    rwa [hQ₀] at he
  have hfinal : (τ ((1-D)*G)).re ≤ 8*a*(n+1:ℝ)^2/b := by
    calc
      _ ≤ (4*(n+1:ℝ)^2/b)*(2*a) := hleak.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
      _ = _ := by ring
  refine ⟨hz,hdiag.trans htrace,OperatorTrace.projection_pair_trace_nonneg S τ htr (1-D) G hd.one_sub hG,
    hleak,hupper,hfinal,?_⟩
  intro G' hG' ht hs
  have he := OperatorTrace.same_trace_supported_rounding τ.toLinearMap.toAddMonoidHom htr G G' D hG hG'
    (by change τ G'=τ G; rw [ht,hdiag,htrace]) hs
  change τ (star (G-G')*(G-G'))=2*τ ((1-D)*G) at he
  have hre : (τ (star (G-G')*(G-G'))).re=2*(τ ((1-D)*G)).re := by rw [he]; simp
  have hsq := Real.sq_sqrt (OperatorTrace.trace_square_nonneg S τ (G-G'))
  refine ⟨hsq.trans hre,?_⟩
  rw [hsq,hre]
  calc
    _ ≤ 2*(8*a*(n+1:ℝ)^2/b) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ = _ := by ring

end SynchronousBinary.ClockInterval
