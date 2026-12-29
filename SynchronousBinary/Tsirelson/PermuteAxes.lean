import SynchronousBinary.Tsirelson.PermuteLabels
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Full symmetric action for two axes through a common simple diagonal
point. This argument works in any finite Galois realization of all roots. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv Polynomial Matrix
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Field K] [Field L] [Algebra R K]
    [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsDomain R] [IsIntegrallyClosed R] in
theorem integral_labels (M : Matrix ι ι R) (r : ι → L)
    (hp : M.charpoly.map (algebraMap R L) = ∏ i, (X - C (r i))) :
    ∃ s : ι → integralClosure R L, (∀ i, algebraMap (integralClosure R L) L (s i) = r i) ∧
      ((algebraMap R (integralClosure R L)).mapMatrix M).charpoly = ∏ i, (X - C (s i)) := by
  have hr : ∀ i, IsIntegral R (r i) := by
    intro i
    refine ⟨M.charpoly,M.charpoly_monic,?_⟩
    rw [eval₂_eq_eval_map,hp,eval_product]
    exact ⟨i,rfl⟩
  let s := fun i => (⟨r i,hr i⟩ : integralClosure R L)
  refine ⟨s,fun _ => rfl,?_⟩
  let t := algebraMap (integralClosure R L) L
  have ht : Function.Injective t := Subtype.val_injective
  apply Polynomial.map_injective t ht
  rw [RingHom.mapMatrix_apply,charpoly_map,Polynomial.map_map,Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C]
  exact hp

variable [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]

include R S K L in
omit [IsDomain R] [IsIntegrallyClosed R] [IsIntegralClosure S R L] [FiniteDimensional K L] [IsGalois K L]
  [IsDomain S] in
theorem faithful_integral : FaithfulSMul R S := by
  apply (faithfulSMul_iff_algebraMap_injective R S).mpr
  intro x y he
  apply IsFractionRing.injective R K
  apply (algebraMap K L).injective
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L,he]

end

variable {U V J J' : Type*} [CommRing U] [IsDomain U] [IsIntegrallyClosed U] [CharZero U]
    [CommRing V] [IsDomain V] [Fintype J] [Fintype J']
    {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) R} {a b : J → Fin (n+1)}
    {a' b' : J' → Fin (n+1)} {φ χ : R →+* U}

section
variable [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]

include R S K L in
theorem full_of_integral_axes (H : Axis M a b φ) (G : Axis M a' b' χ)
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (δ : R →+* V) (d : Fin (n+1) → V) (hd : δ.mapMatrix M = diagonal d)
    (hi : Function.Injective d) (hφ : RingHom.ker φ ≤ RingHom.ker δ)
    (hχ : RingHom.ker χ ≤ RingHom.ker δ)
    (s : Fin (n+1) → S)
    (hp : ((algebraMap R S).mapMatrix M).charpoly = ∏ i, (X - C (s i))) :
    Function.Injective (fun i => algebraMap S L (s i)) ∧
      Full K (fun i => algebraMap S L (s i)) := by
  obtain ⟨hf,hv⟩ := integral_action (R := R) (S := S) (K := K) (L := L)
  have := faithful_integral (R := R) (S := S) (K := K) (L := L)
  have := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have := Algebra.IsInvariant.isIntegral R S (S ≃ₐ[R] S)
  have := RingHom.ker_isPrime δ
  obtain ⟨D,hD,hov⟩ := (inferInstance : Nonempty ((RingHom.ker δ).primesOver S)).some
  obtain ⟨π,hp',hsep,hdiag⟩ := label_roots hp δ d hd hi D
  let t := fun i => s (π i)
  have hr : ∀ k, ((algebraMap R S).mapMatrix M).charpoly.eval (t k) = 0 := by
    intro k
    rw [hp',eval_product]
    exact ⟨k,rfl⟩
  have hi' : Function.Injective (fun i => algebraMap S L (t i)) := by
    intro i j hij
    exact hsep (congrArg (Ideal.Quotient.mk D) (IsFractionRing.injective S L hij))
  have hfull : Full K (fun i => algebraMap S L (t i)) := by
    apply full_of_adjacent
    intro k
    suffices hh : ∃ σ : S ≃ₐ[R] S, ∀ i, σ (t i) = t (swap k.castSucc k.succ i) by
      obtain ⟨σ,hσ⟩ := hh
      refine ⟨(galRestrict R K L S).symm σ,fun i => ?_⟩
      rw [galRestrict_symm_algebraMap_apply,hσ]
    rcases hc k with ⟨j,ha,hb⟩ | ⟨j,ha,hb⟩
    · rw [← ha,← hb]
      exact H.action D (hφ.trans_eq hov.over) t hsep (closed_roots hp') hdiag hr j
    · rw [← ha,← hb]
      exact G.action D (hχ.trans_eq hov.over) t hsep (closed_roots hp') hdiag hr j
  refine ⟨?_,?_⟩
  · have he := hi'.comp π.symm.injective
    simpa [Function.comp_def,t] using he
  · intro ρ
    obtain ⟨σ,hσ⟩ := hfull.relabel π.symm.injective (π.symm.injective.comp ρ.injective)
    exact ⟨σ,by simpa [t,Function.comp_def] using hσ⟩

end

include R K L in
theorem full_of_axes (H : Axis M a b φ) (G : Axis M a' b' χ)
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (δ : R →+* V) (d : Fin (n+1) → V) (hd : δ.mapMatrix M = diagonal d)
    (hi : Function.Injective d) (hφ : RingHom.ker φ ≤ RingHom.ker δ)
    (hχ : RingHom.ker χ ≤ RingHom.ker δ)
    (r : Fin (n+1) → L)
    (hp : M.charpoly.map (algebraMap R L) = ∏ i, (X - C (r i))) :
    Function.Injective r ∧ Full K r := by
  obtain ⟨s,he,hs⟩ := integral_labels M r hp
  have h := full_of_integral_axes (K := K) (L := L) H G hc δ d hd hi hφ hχ s hs
  simpa only [he] using h

end SynchronousBinary.Tsirelson.Permute
