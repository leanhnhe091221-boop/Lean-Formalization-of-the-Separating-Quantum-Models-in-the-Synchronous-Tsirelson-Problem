import SynchronousBinary.Shared.Traces.FactorCorners
import SynchronousBinary.Shared.Analysis.PartialIsometryStrongLimit
import SynchronousBinary.Shared.Analysis.PartialIsometryExtension
import Mathlib.Order.Zorn

/-! Equal-trace projections in an actual factor are equivalent. Zorn upper
bounds are constructed by strong limits, not assumed as comparison data. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.VonNeumannFactor
open scoped ComplexOrder
open VonNeumannOrder VonNeumannProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem equal_trace_projection_equivalence (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : τ P=τ Q) :
    ∃ V : M.toStarSubalgebra, star V*V=Q ∧ V*star V=P ∧ V*(star V*V)=V := by
  let S : Set (PartialIsometry M) := {V | V.initial≤Q ∧ V.final≤P}
  let Z := PartialIsometry.zero M
  have hZ : Z∈S := by
    constructor
    · simpa only [Z,PartialIsometry.zero,PartialIsometry.initial,star_zero,zero_mul] using hQ.nonneg
    · simpa only [Z,PartialIsometry.zero,PartialIsometry.final,star_zero,zero_mul] using hP.nonneg
  obtain ⟨V,hVS,hmax⟩ := zorn_le₀ S (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with he | hne
    · exact ⟨Z,hZ,by simp [he]⟩
    · letI : Nonempty c := hne.to_subtype
      letI : IsDirectedOrder c := hchain.directedOn.isDirectedOrder
      obtain ⟨W,_,hW,hWi,hWf⟩ := PartialIsometry.monotone_strong_limit
        (fun V : c => V.val) (fun _ _ h => h)
      refine ⟨W,⟨hWi ⟨Q,hQ⟩ (fun U => (hc U.property).1),
        hWf ⟨P,hP⟩ (fun U => (hc U.property).2)⟩,fun U hU => hW ⟨U,hU⟩⟩)
  have hI : V.initial≤Q := hVS.1
  have hF : V.final≤P := hVS.2
  have hQsub : IsStarProjection (Q-V.initial) := V.initial_projection.sub_of_mul_eq_left hQ
    ((V.initial_projection.le_iff_mul_eq_left hQ).mp hI)
  have hPsub : IsStarProjection (P-V.final) := V.final_projection.sub_of_mul_eq_left hP
    ((V.final_projection.le_iff_mul_eq_left hP).mp hF)
  have hvtrace : τ V.initial=τ V.final := htr (star V.val) V.val
  have hdifftrace : τ (Q-V.initial)=τ (P-V.final) := by rw [map_sub,map_sub,hPQ,hvtrace]
  have hz (R : M.toStarSubalgebra) (hR : IsStarProjection R) (ht : τ R=0) : R=0 :=
    hfaith R (by rw [hR.isSelfAdjoint.star_eq,hR.isIdempotentElem.eq,ht])
  have hQzero : Q-V.initial=0 := by
    by_contra hQ0
    have hP0 : P-V.final≠0 := by
      intro he
      apply hQ0
      apply hz _ hQsub
      rw [hdifftrace,he,map_zero]
    obtain ⟨U,hU0,_,_,hUi,hUf,hUtr⟩ := nonzero_corner_partial_isometry M hfactor
      (P-V.final) (Q-V.initial) hPsub hQsub hP0 hQ0
    let R : PartialIsometry M := ⟨U,hUtr⟩
    obtain ⟨W,hWi,hWf,hle,hne⟩ := PartialIsometry.corner_extension P Q hP hQ V R hI hF hUi hUf hU0
    exact hne (le_antisymm (hmax ⟨hWi,hWf⟩ hle) hle)
  have hPzero : P-V.final=0 := by
    apply hz _ hPsub
    rw [←hdifftrace,hQzero,map_zero]
  exact ⟨V.val,(sub_eq_zero.mp hQzero).symm,(sub_eq_zero.mp hPzero).symm,V.triple⟩

end SynchronousBinary.VonNeumannFactor
