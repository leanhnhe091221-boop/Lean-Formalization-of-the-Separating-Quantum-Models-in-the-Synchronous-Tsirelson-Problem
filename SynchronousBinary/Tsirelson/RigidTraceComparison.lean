import SynchronousBinary.Tsirelson.RigidTraceBalance
import SynchronousBinary.FactorProjectionEquivalence

/-! Comparison of projections up to conjugation in a finite factor, with
the exact squared trace norm of their difference. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open VonNeumannOrder VonNeumannProjection VonNeumannFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma maximal_match (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ V : PartialIsometry M, V.initial ≤ Q ∧ V.final ≤ P ∧
      (V.initial = Q ∨ V.final = P) := by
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
    · let : Nonempty c := hne.to_subtype
      let : IsDirectedOrder c := hchain.directedOn.isDirectedOrder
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
  refine ⟨V,hI,hF,?_⟩
  by_contra! h
  obtain ⟨U,hU0,_,_,hUi,hUf,hUtr⟩ := nonzero_corner_partial_isometry M hfactor
    (P-V.final) (Q-V.initial) hPsub hQsub (sub_ne_zero.mpr (Ne.symm h.2))
    (sub_ne_zero.mpr (Ne.symm h.1))
  let R : PartialIsometry M := ⟨U,hUtr⟩
  obtain ⟨W,hWi,hWf,hle,hne⟩ := PartialIsometry.corner_extension P Q hP hQ V R hI hF hUi hUf hU0
  exact hne (le_antisymm (hmax ⟨hWi,hWf⟩ hle) hle)

lemma complete_partial (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (V : PartialIsometry M) :
    ∃ u : M.toStarSubalgebra, star u*u=1 ∧ u*star u=1 ∧ u*V.initial=V.val := by
  have he : τ (1-V.final) = τ (1-V.initial) := by
    rw [map_sub,map_sub,PartialIsometry.final,PartialIsometry.initial,htr]
  obtain ⟨w,hi,hf,ht⟩ := equal_trace_projection_equivalence M hfactor τ htr hfaith
    _ _ V.final_projection.one_sub V.initial_projection.one_sub he
  let W : PartialIsometry M := ⟨w,ht⟩
  change W.initial = _ at hi
  change W.final = _ at hf
  obtain ⟨U,_,hu,hv,h⟩ := V.orthogonal_add W
    (by rw [hi,V.initial_projection.mul_one_sub_self])
    (by rw [hf,V.final_projection.mul_one_sub_self])
  rw [hi,add_sub_cancel] at hu
  rw [hf,add_sub_cancel] at hv
  exact ⟨U.val,hu,hv,PartialIsometry.extension h⟩

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma comparable_dist (τ : B →ₚ[ℂ] ℂ) {P Q : B}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (he : Q ≤ P) :
    sq τ (P-Q) ≤ |(τ P).re - (τ Q).re| := by
  have h := hQ.sub_of_mul_eq_left hP ((hQ.le_iff_mul_eq_left hP).mp he)
  rw [sq_trace,h.isSelfAdjoint.star_eq,h.isIdempotentElem.eq,tr,map_sub,Complex.sub_re]
  exact le_abs_self _

theorem compare_factor (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ u : M.toStarSubalgebra, star u*u=1 ∧ u*star u=1 ∧
      ‖τ.toPreGNS (P-u*Q*star u)‖^2 ≤ |(τ P).re - (τ Q).re| := by
  obtain ⟨V,hi,hf,hh⟩ := maximal_match M hfactor P Q hP hQ
  obtain ⟨u,hU,hU',hu⟩ := complete_partial M hfactor τ htr hfaith V
  refine ⟨u,hU,hU',?_⟩
  let φ := Unitary.conjStarAlgAut ℂ M.toStarSubalgebra (⟨u,hU,hU'⟩ : unitary M.toStarSubalgebra)
  have e (x : M.toStarSubalgebra) : φ x = u*x*star u := by
    simp only [φ,Unitary.conjStarAlgAut_apply]
  have et : τ (φ Q) = τ Q := by rw [e,htr,← mul_assoc,hU,one_mul]
  have ev : φ V.initial = V.final := by
    have h' : V.initial*star u=star V.val := by
      simpa only [star_mul,V.initial_projection.isSelfAdjoint.star_eq] using congrArg star hu
    rw [e,hu]
    calc
      _ = V.val * (V.initial * star u) := by rw [←mul_assoc,V.mul_initial]
      _ = V.final := by rw [h']; rfl
  rw [← e,← et]
  rcases hh with h|h
  · rw [← h,ev]
    exact comparable_dist τ hP V.final_projection hf
  · have hle : P ≤ φ Q := by
      rw [← h,← ev, (V.initial_projection.map φ).le_iff_mul_eq_left (hQ.map φ),← map_mul,
        (V.initial_projection.le_iff_mul_eq_left hQ).mp hi]
    rw [abs_sub_comm,← norm_neg,← map_neg,neg_sub]
    exact comparable_dist τ (hQ.map φ) hP hle

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
