import SynchronousBinary.FactorProjectionEquivalence
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Data.Matrix.Basis

/-! Comparison against arbitrary traces using central cuts. The maximal
partial isometry and central support arguments are adapted from
FactorProjectionEquivalence and FactorCorners. No factor assumption is
needed. All uses of the reference trace are on central cut inequalities. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson.CentralCut
open scoped ComplexOrder
open OperatorSupport VonNeumannOrder VonNeumannProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The central support of the second corner separates two projections
when all the connecting operators vanish. -/
theorem central_support (M : VonNeumannAlgebra H)
    (P Q : M.toStarSubalgebra) (h : ∀ X : M.toStarSubalgebra, P * X * Q = 0) :
    ∃ Z : M.toStarSubalgebra, IsStarProjection Z ∧ (∀ A, Commute Z A) ∧
      Z * Q = Q ∧ P * Z = 0 := by
  let K₀ : Submodule ℂ H := ⨆ A : M.toStarSubalgebra, ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range
  let K := K₀.topologicalClosure
  have hinv (Y : H →L[ℂ] H) (hY : Y∈M) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    let B : M.toStarSubalgebra := ⟨Y,hY⟩*A
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) B)
    refine ⟨v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      (show ((B*Q : M.toStarSubalgebra) : H →L[ℂ] H)=Y*((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) from mul_assoc Y _ _)
  have hcinv (Y : H →L[ℂ] H) (hY : Y∈M.commutant) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) A)
    refine ⟨Y v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      ((VonNeumannAlgebra.mem_commutant_iff.mp hY) ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) (A*Q).property)
  have hZm : K.starProjection∈M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hcinv Y hY
  have hZc : K.starProjection∈M.commutant := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M.commutant).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hinv Y (by simpa only [M.commutant_commutant] using hY)
  let Z : M.toStarSubalgebra := ⟨K.starProjection,hZm⟩
  have hZ : IsStarProjection Z := by
    constructor <;> apply Subtype.ext
    · exact (isStarProjection_starProjection (U:=K)).isIdempotentElem.eq
    · exact (isStarProjection_starProjection (U:=K)).isSelfAdjoint.star_eq
  have hcentral : ∀ A : M.toStarSubalgebra, Commute Z A := by
    intro A
    apply Subtype.ext
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hZc) (A : H →L[ℂ] H) A.property).symm
  have hZQ : Z*Q=Q := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply Submodule.starProjection_eq_self_iff.mpr
    apply K₀.le_topologicalClosure
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) 1)
    exact ⟨u,by simp⟩
  have hK : K≤(P : H →L[ℂ] H).ker := by
    apply K₀.topologicalClosure_minimal _ (P : H →L[ℂ] H).isClosed_ker
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    change (P : H →L[ℂ] H) (((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) v)=0
    have hz : P*(A*Q)=0 := by rw [←mul_assoc,h A]
    exact congrArg (fun T : M.toStarSubalgebra => (T : H →L[ℂ] H) v) hz
  have hPZ : P*Z=0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    exact hK (K.starProjection_apply_mem u)

  exact ⟨Z,hZ,hcentral,hZQ,hPZ⟩

/-- A nonzero product suffices to obtain the partial isometry. -/
private theorem corner_isometry (M : VonNeumannAlgebra H)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (X : M.toStarSubalgebra) (hX : P*X*Q ≠ 0) :
    ∃ V : M.toStarSubalgebra, V≠0 ∧ IsStarProjection (star V*V) ∧
      IsStarProjection (V*star V) ∧ star V*V≤Q ∧ V*star V≤P ∧ V*(star V*V)=V := by
  let T := P*X*Q
  obtain ⟨V,hVa,hVi,hVf,hVP⟩ := polar_supported M T
  have hTQ : T*Q=T := by dsimp only [T]; rw [mul_assoc,hQ.isIdempotentElem.eq]
  have hPT : P*T=T := by dsimp only [T]; rw [←mul_assoc,←mul_assoc,hP.isIdempotentElem.eq]
  have hQs : Q*star T=star T := by
    simpa only [star_mul,hQ.isSelfAdjoint.star_eq] using congrArg star hTQ
  refine ⟨V,?_,hVi.symm ▸ support_isProjection M (star T),hVf.symm ▸ support_isProjection M T,?_,?_,?_⟩
  · intro hv
    apply hX
    exact hVa.symm.trans (by rw [hv,zero_mul])
  · rw [hVi]
    exact leftSupport_minimal (star (T : H →L[ℂ] H)) (Q : H →L[ℂ] H)
      (hQ.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hQs)
  · rw [hVf]
    exact leftSupport_minimal (T : H →L[ℂ] H) (P : H →L[ℂ] H)
      (hP.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hPT)
  · rwa [hVi]



/-- Strict inequalities for all nonzero central cuts of one trace imply
a weak inequality for every other trace, including nonnormal traces. -/
theorem projection_comparison (M : VonNeumannAlgebra H)
    (τ σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hσ : ∀ a b, σ (a*b)=σ (b*a))
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcut : ∀ Z : M.toStarSubalgebra, IsStarProjection Z → (∀ A, Commute Z A) →
      Z ≠ 0 → (τ (Z*P)).re < (τ (Z*Q)).re) :
    (σ P).re ≤ (σ Q).re := by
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

  have hres (X : M.toStarSubalgebra) : (P-V.final)*X*(Q-V.initial)=0 := by
    by_contra hx
    obtain ⟨U,hU0,_,_,hUi,hUf,hUtr⟩ := corner_isometry M
      (P-V.final) (Q-V.initial) hPsub hQsub X hx
    let R : PartialIsometry M := ⟨U,hUtr⟩
    obtain ⟨W,hWi,hWf,hle,hne⟩ := PartialIsometry.corner_extension P Q hP hQ V R hI hF hUi hUf hU0
    exact hne (le_antisymm (hmax ⟨hWi,hWf⟩ hle) hle)
  obtain ⟨E,hE,hc,heQ,heP⟩ := central_support M _ _ hres
  have hPzero : P-V.final=0 := by
    by_contra hn
    have hne : 1-E ≠ 0 := by
      intro hz
      exact hn (by simpa [← sub_eq_zero.mp hz] using heP)
    have hcom (A : M.toStarSubalgebra) : Commute (1-E) A := by
      show (1-E)*A=A*(1-E)
      rw [sub_mul,mul_sub,mul_one,one_mul,(hc A).eq]
    have ht := hcut (1-E) hE.one_sub hcom hne
    have heq : τ ((1-E)*V.initial) = τ ((1-E)*V.final) := by
      change τ ((1-E)*(star V.val*V.val)) = τ ((1-E)*(V.val*star V.val))
      rw [← mul_assoc, htr, ← mul_assoc, ← (hcom V.val).eq, mul_assoc]
    have hq : (1-E)*(Q-V.initial)=0 := by rw [sub_mul, one_mul, heQ, sub_self]
    have hp : 0 ≤ (τ ((1-E)*(P-V.final))).re :=
      (Complex.nonneg_iff.mp (τ.map_nonneg
        (hE.one_sub.mul hPsub (hcom _)).nonneg)).1
    have hh := congrArg τ hq
    rw [mul_sub, map_sub, map_zero, heq] at hh
    rw [mul_sub, map_sub, Complex.sub_re, ← sub_eq_zero.mp hh] at hp
    exact (not_lt.mpr (sub_nonneg.mp hp)) ht
  have hs : σ V.initial = σ V.final := hσ (star V.val) V.val
  rw [sub_eq_zero.mp hPzero, ← hs]
  exact (Complex.le_def.mp (σ.monotone hI)).1

end SynchronousBinary.Tsirelson.CentralCut
