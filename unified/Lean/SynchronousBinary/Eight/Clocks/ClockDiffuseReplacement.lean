import SynchronousBinary.Shared.Traces.DiffuseSupportedReplacement
import SynchronousBinary.Eight.Clocks.ClockTracialLeakage
import SynchronousBinary.Eight.Clocks.ClockSupportedPullback

/-! Existence and quantitative error of the first-seven supported replacement, from scalar
clock moments in the matching realization. No reference projection in that algebra is assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockInterval
open ClockCoordinates
open scoped ComplexOrder
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem exists_clock_replacement (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (b η : ℝ) (hb : 0<b) (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (M : VonNeumannAlgebra (Space (Fin (n+1)) H))
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ R T, τ (R*T)=τ (T*R))
    (hfaith : ∀ R, τ (star R*R)=0 → R=0)
    (hdiff : VonNeumannProjection.Diffuse M)
    (hnormal : VonNeumannProjection.NormalOnProjections M τ)
    (Q₀ Q₁ D G : M.toStarSubalgebra)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hG : IsStarProjection G) (htrace : τ G=1) (hsize : 1≤(τ D).re)
    (hzero : τ (Q₀*G)=0) (hupper : (τ (Q₁*G)).re≤η) :
    Q₀*G=0 ∧ 0≤(τ ((1-D)*G)).re ∧
    (τ ((1-D)*G)).re≤(4*(n+1:ℝ)^2/b)*η ∧
    ∃ E : M.toStarSubalgebra, ∃ g : Fiber J H →L[ℂ] Fiber J H,
      IsStarProjection E ∧ E≤D ∧ τ E=1 ∧ E*G=D*G ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2≤(8*(n+1:ℝ)^2/b)*η ∧
      IsStarProjection g ∧
      g=(ClockSubspace.embedding P.label x).adjoint.comp
        ((E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H).comp (ClockSubspace.embedding P.label x)) ∧
      (ClockSubspace.embedding P.label x).comp (g.comp (ClockSubspace.embedding P.label x).adjoint)=
        (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) := by
  have hq₀ : IsStarProjection Q₀ := projection_of_coe M.toStarSubalgebra Q₀ (hQ₀ ▸ q_isStarProjection x hx hx1 _)
  have hq₁ : IsStarProjection Q₁ := projection_of_coe M.toStarSubalgebra Q₁ (hQ₁ ▸ q_isStarProjection x hx hx1 _)
  have hd : IsStarProjection D := projection_of_coe M.toStarSubalgebra D (hD ▸
    ClockSubspace.projection_isStarProjection P.label P.surjective x hx hx1)
  have hz : Q₀*G=0 := OperatorTrace.projection_pair_zero_of_faithful τ.toLinearMap.toAddMonoidHom htr
    hfaith Q₀ G hq₀ hG hzero
  have hi := interval_estimates (H := H) P x hx hx1 1 b hb (fun j => by linarith [hx (P.first j)]) hinterior
  have hleak : (τ ((1-D)*G)).re≤(4*(n+1:ℝ)^2/b)*(τ (Q₁*G)).re := by
    apply OperatorTrace.projection_pair_trace_bound M.toStarSubalgebra τ htr (1-D) Q₁ G hd.one_sub hq₁ hG
    intro u
    change ‖(G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u-
      (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
        ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)‖^2≤_
    rw [hD,hQ₁]
    apply hi.2.2
    have he := congrArg (fun R : M.toStarSubalgebra =>
      (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u) hz
    change (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)
      ((G : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) u)=0 at he
    rwa [hQ₀] at he
  have hfinal := hleak.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
  obtain ⟨E,hE,hED,hEt,hEG,herr⟩ := VonNeumannProjection.exists_supported_replacement M τ htr
    hdiff hnormal D G hd hG (by simpa [htrace] using hsize)
  have hDE : D*E=E := by
    have he := congrArg star (VonNeumannProjection.projection_mul_of_le M E D hE hd hED)
    simpa only [star_mul,hd.isSelfAdjoint.star_eq,hE.isSelfAdjoint.star_eq] using he
  have hDE' : ClockSubspace.projection P.label x*(E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=
      (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) := by
    rw [← hD]
    exact congrArg (fun R : M.toStarSubalgebra =>
      (R : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)) hDE
  obtain ⟨g,hg,hge,hreconstruct⟩ := ClockSubspace.supported_projection_pullback P.label P.surjective x hx hx1
    (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) (hE.map M.toStarSubalgebra.subtype) hDE'
  refine ⟨hz,OperatorTrace.projection_pair_trace_nonneg M.toStarSubalgebra τ htr (1-D) G hd.one_sub hG,
    hfinal,E,g,hE,hED,hEt.trans htrace,hEG,herr,?_,hg,hge,hreconstruct⟩
  rw [herr]
  calc
    _≤2*((4*(n+1:ℝ)^2/b)*η) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _=_ := by ring

end SynchronousBinary.ClockInterval
