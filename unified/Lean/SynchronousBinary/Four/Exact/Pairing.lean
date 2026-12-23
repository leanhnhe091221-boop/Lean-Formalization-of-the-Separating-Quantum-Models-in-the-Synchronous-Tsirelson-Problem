import SynchronousBinary.Four.Exact.Euler

/-!
# The trace pairing in Proposition 4.3

We test the dual of (4.2) on rank-one maps, using ordinary unnormalized
traces. This proves injectivity without choosing bases of the quotients.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Tuples of endomorphisms viewed as maps from V/Zᵢ to Uᵢ. -/
def arrows (U Z : System V) : Submodule ℂ (Fin 4 → End ℂ V) where
  carrier := {F | (∀ i x, F i x ∈ U i) ∧ (∀ i x, x ∈ Z i → F i x = 0)}
  zero_mem' := ⟨fun i _ => (U i).zero_mem, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF,hF'⟩ ⟨hG,hG'⟩
    exact ⟨fun i x => (U i).add_mem (hF i x) (hG i x),
      fun i x hx => by simp [hF' i x hx, hG' i x hx]⟩
  smul_mem' := by
    rintro a F ⟨hF,hF'⟩
    exact ⟨fun i x => (U i).smul_mem a (hF i x), fun i x hx => by simp [hF' i x hx]⟩

lemma trace_of_lands_and_kills (Y : Submodule ℂ V) (f : End ℂ V)
    (hi : ∀ x, f x ∈ Y) (hk : ∀ x ∈ Y, f x = 0) :
    LinearMap.trace ℂ V f = 0 := by
  apply IsNilpotent.eq_zero
  apply LinearMap.isNilpotent_trace_of_isNilpotent
  refine ⟨2, ?_⟩
  rw [sq]
  exact LinearMap.ext fun x => hk _ (hi x)

variable [FiniteDimensional ℂ V]

/-- Injectivity of the trace dual of a surjective boundary map. -/
lemma zero_of_sum_zero {U Z : System V} (hs : Function.Surjective (boundary U Z))
    (F : arrows U Z) (h : ∑ i, F.val i = 0) : F = 0 := by
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro x
  change F.val i x = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let R : End ℂ V := φ.smulRight x
  let T (j : Fin 4) : End ℂ V := if i = j then R else 0
  obtain ⟨A,hA⟩ := hs (fun j => boundary U Z (T j) j)
  have hdiff (j : Fin 4) (v : V) (hv : v ∈ U j) : A v - T j v ∈ Z j := by
    apply (Submodule.Quotient.eq (Z j)).mp
    exact LinearMap.congr_fun (congrFun hA j) ⟨v,hv⟩
  have hpair (j) : LinearMap.trace ℂ V (F.val j * A) =
      LinearMap.trace ℂ V (F.val j * T j) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub]
    apply trace_of_lands_and_kills (U j)
    · exact fun _ => F.property.1 j _
    · exact fun v hv => F.property.2 j _ (hdiff j v hv)
  have ht : (∑ j, LinearMap.trace ℂ V (F.val j * T j)) = 0 := by
    simp_rw [← hpair]
    rw [← map_sum, ← Finset.sum_mul, h, zero_mul, map_zero]
  rw [Finset.sum_eq_single i] at ht
  · have he : F.val i * T i = φ.smulRight (F.val i x) := by
      ext v
      simp [T, R, Module.End.mul_apply]
    rwa [he, LinearMap.trace_smulRight] at ht
  · intro j _ hj
    simp [T, Ne.symm hj]
  · simp

/-- If the sum preserves the systems, it would either vanish or be an
isomorphism. In the second case the identity would have trace zero. -/
lemma sum_zero_of_preserves {U Z : System V} (hu : Stable U) (hz : Stable Z)
    (hs : slope Z = slope U) (F : arrows U Z) (hp : Preserves Z U (∑ i, F.val i)) :
    ∑ i, F.val i = 0 := by
  by_contra hn
  obtain ⟨hb,hm⟩ := hz.iso_of_nonzero hu rfl hs hp hn
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective (∑ i, F.val i) hb
  have he : ∀ i, (Z i).map e.toLinearMap = U i := hm
  have htr (i) : LinearMap.trace ℂ V (F.val i * e.symm.toLinearMap) = 0 :=
    trace_of_lands_and_kills (U i) _ (fun _ => F.property.1 i _)
      (fun _ hv => F.property.2 i _ (inverse_mem he i hv))
  have hsum : (∑ i, F.val i) * e.symm.toLinearMap = (1 : End ℂ V) :=
    LinearMap.ext fun x => e.apply_symm_apply x
  have hzero := congrArg (LinearMap.trace ℂ V) hsum
  rw [Finset.sum_mul, map_sum, LinearMap.trace_one] at hzero
  simp only [htr, Finset.sum_const_zero] at hzero
  have hpos : 0 < finrank ℂ V := by
    have hv := hu.pos
    unfold dimC at hv
    exact_mod_cast hv
  exact (Nat.cast_ne_zero (R := ℂ).mpr hpos.ne') hzero.symm

theorem Stable.arrows_vanish {U : System V} (hu : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) (F : arrows U (U ∘ σ))
    (hp : Preserves (U ∘ σ) U (∑ i, F.val i)) : F = 0 :=
  zero_of_sum_zero (hu.boundary_surjective hs σ) F
    (sum_zero_of_preserves hu (hu.perm σ) (slope_perm U σ) F hp)

end SynchronousBinary.FourExact
