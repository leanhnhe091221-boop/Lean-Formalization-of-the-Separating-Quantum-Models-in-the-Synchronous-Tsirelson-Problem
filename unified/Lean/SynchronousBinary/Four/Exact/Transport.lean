import SynchronousBinary.Four.Exact.Translations

/-!
# Transport of the pencil

An automorphism of the scalar field permutes systems of subspaces. It
preserves all the dimensions and therefore also stability. By uniqueness
in Lemma 4.2 it preserves the isomorphism class in slope below two.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private def twist (τ : ℂ ≃+* ℂ) (n : ℕ) :
    (Fin n → ℂ) ≃ₛₗ[(τ : ℂ →+* ℂ)] (Fin n → ℂ) where
  toFun x i := τ (x i)
  invFun x i := τ.symm (x i)
  left_inv x := funext fun i => τ.symm_apply_apply (x i)
  right_inv x := funext fun i => τ.apply_symm_apply (x i)
  map_add' x y := funext fun i => τ.map_add (x i) (y i)
  map_smul' a x := funext fun i => τ.map_mul a (x i)

def scalarChange (τ : ℂ ≃+* ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : V ≃ₛₗ[(τ : ℂ →+* ℂ)] V :=
  let b := (Module.finBasis ℂ V).equivFun
  (b.trans (twist τ _)).trans b.symm

variable {τ : ℂ ≃+* ℂ}

lemma dimC_semi [FiniteDimensional ℂ V] (e : V ≃ₛₗ[(τ : ℂ →+* ℂ)] W) :
    dimC V = dimC W := by
  let f : V ≃ₗ[ℂ] W := (scalarChange τ.symm V).trans e
  unfold dimC
  rw [f.finrank_eq]

lemma dimC_map_semi [FiniteDimensional ℂ V] (e : V ≃ₛₗ[(τ : ℂ →+* ℂ)] W)
    (Y : Submodule ℂ V) : dimC (Y.map e.toLinearMap) = dimC Y :=
  (dimC_semi (τ := τ) (e.submoduleMap Y)).symm

lemma Stable.transport [FiniteDimensional ℂ V] {U : System V} {Z : System W}
    (hu : Stable U) (e : V ≃ₛₗ[(τ : ℂ →+* ℂ)] W) (he : ∀ i, (U i).map e.toLinearMap = Z i) :
    Stable Z := by
  have hd := dimC_semi (τ := τ) e
  have hs : slope Z = slope U := by
    rw [slope, slope, ← hd]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← he i, dimC_map_semi (τ := τ) e]
  refine ⟨hd ▸ hu.pos, ?_⟩
  intro Y h₀ h₁
  let X := Y.comap e.toLinearMap
  have hx : X.map e.toLinearMap = Y := Submodule.map_comap_eq_of_surjective e.surjective Y
  have hx₀ : X ≠ ⊥ := by
    intro h
    rw [h, Submodule.map_bot] at hx
    exact h₀ hx.symm
  have hx₁ : X ≠ ⊤ := by
    intro h
    rw [h, Submodule.map_top, range_eq_top.mpr e.surjective] at hx
    exact h₁ hx.symm
  have hh : weight Z Y = weight U X := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← he i, ← hx, ← Submodule.map_inf e.toLinearMap e.injective,
      dimC_map_semi (τ := τ) e]
  rw [hh, hs, ← hx, dimC_map_semi (τ := τ) e]
  exact hu.lt X hx₀ hx₁

lemma Stable.semilinear [FiniteDimensional ℂ V] {U : System V}
    (hu : Stable U) (hs : slope U < 2) (τ : ℂ ≃+* ℂ) :
    ∃ e : V ≃ₛₗ[(τ : ℂ →+* ℂ)] V, ∀ i, (U i).map e.toLinearMap = U i := by
  let f := scalarChange τ V
  let Z : System V := fun i => (U i).map f.toLinearMap
  have hz : Stable Z := hu.transport (τ := τ) f (fun _ => rfl)
  obtain ⟨g,hg⟩ := hu.unique hz hs rfl (fun i => (dimC_map_semi (τ := τ) f (U i)).symm)
  refine ⟨f.trans g.symm, fun i => ?_⟩
  change (U i).map (g.symm.toLinearMap.comp f.toLinearMap) = U i
  rw [Submodule.map_comp, Submodule.map_symm_eq_iff]
  exact hg i

lemma map_weights (c : Fin 6 → ℂ) (τ : ℂ ≃+* ℂ) (i j : Fin 4) :
    τ (sixWeights c i j) = sixWeights (τ ∘ c) i j := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

lemma Good.pullback {U : System V} {Z : System W} {σ : Equiv.Perm (Fin 4)}
    {c : Fin 6 → ℂ} (e : V ≃ₛₗ[(τ : ℂ →+* ℂ)] W) (he : ∀ i, (U i).map e.toLinearMap = Z i)
    (hg : Good (τ ∘ c) Z (Z ∘ σ)) : Good c U (U ∘ σ) := by
  rw [Good, ← ker_eq_bot, ker_eq_bot']
  intro F hF
  have him (i : Fin 4) {x : V} (hx : x ∈ U i) : e x ∈ Z i := by
    rw [← he i]
    exact Submodule.mem_map_of_mem hx
  have hinv (i : Fin 4) {y : W} (hy : y ∈ Z i) : e.symm y ∈ U i := by
    rw [← he i, Submodule.map_equiv_eq_comap_symm] at hy
    exact hy
  let G : Fin 4 → End ℂ W := fun i => (e.arrowCongr e) (F.val i)
  have gapply (i) (y : W) : G i y = e (F.val i (e.symm y)) := rfl
  have hh : G = 0 := by
    apply hg.vanish
    · intro j y
      rw [gapply]
      exact him j (F.property.1 j _)
    · intro j y hy
      rw [gapply, F.property.2 j _ (hinv (σ j) hy), map_zero]
    · intro i y hy
      have h := him i (pencil_eq_zero.mp hF i (e.symm y) (hinv (σ i) hy))
      rw [map_sum] at h
      simpa only [gapply, map_smulₛₗ, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, map_weights] using h
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro x
  have hh' : G i (e x) = 0 := LinearMap.congr_fun (congrFun hh i) (e x)
  rw [gapply, e.symm_apply_apply] at hh'
  exact e.injective (hh'.trans (map_zero e).symm)

/-- The remark after Proposition 4.3. A translate is good by the finite
spectrum argument. Transport it back by a semilinear automorphism. -/
theorem Stable.good_independent [FiniteDimensional ℂ V] {U : System V}
    (hu : Stable U) (hs : slope U < 2) (σ : Equiv.Perm (Fin 4))
    {a : Fin 6 → ℝ} (ha : AlgebraicIndependent ℚ a) :
    Good (complexWeights a) U (U ∘ σ) := by
  let c := complexWeights a
  let D := pencil U (U ∘ σ)
  obtain ⟨n,hn⟩ := pencil_injective_translate (D c) (D 1) (hu.good_one hs σ)
  obtain ⟨τ,hτ⟩ := translate_independent (independent_complexWeights ha) n
  obtain ⟨e,he⟩ := hu.semilinear hs τ
  apply Good.pullback (τ := τ) e he
  have heq : τ ∘ complexWeights a = c + (n : ℂ) • (1 : Fin 6 → ℂ) := by
    ext i
    simp [hτ, c]
  rw [heq, Good, map_add, map_smul]
  exact hn

lemma Stable.of_equiv [FiniteDimensional ℂ V] {U : System V} {Z : System W}
    (hu : Stable U) (e : V ≃ₗ[ℂ] W) (he : ∀ i, (U i).map e.toLinearMap = Z i) :
    Stable Z :=
  hu.transport (τ := RingEquiv.refl ℂ) e he

lemma Good.of_equiv {U : System V} {Z : System W} {σ : Equiv.Perm (Fin 4)}
    {c : Fin 6 → ℂ} (e : V ≃ₗ[ℂ] W) (he : ∀ i, (U i).map e.toLinearMap = Z i)
    (hg : Good c Z (Z ∘ σ)) : Good c U (U ∘ σ) :=
  Good.pullback (τ := RingEquiv.refl ℂ) e he hg

end SynchronousBinary.FourExact
