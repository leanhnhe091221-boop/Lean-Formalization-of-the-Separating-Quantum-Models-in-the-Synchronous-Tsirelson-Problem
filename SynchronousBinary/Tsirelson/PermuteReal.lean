import SynchronousBinary.Tsirelson.PermuteAxes

/-! Return from the generic field to real parameters. Permutations act
on a common subfield of the reals containing the entire spectrum. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv Polynomial Matrix
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι J : Type*} {e : ι → ℝ}

def RealFull (e : ι → ℝ) : Prop :=
  ∃ L : Subfield ℝ, ∃ s : ι → L, (∀ i, (s i : ℝ) = e i) ∧ Function.Injective s ∧ Full ℚ s

def RealFullFix (T : Set ℝ) (e : ι → ℝ) : Prop :=
  ∃ L : Subfield ℝ, ∃ s : ι → L, (∀ i, (s i : ℝ) = e i) ∧ Function.Injective s ∧
    ∀ π : Equiv.Perm ι, ∃ σ : L ≃ₐ[ℚ] L, (∀ i, σ (s i) = s (π i)) ∧
      ∀ z ∈ T, ∃ y : L, (y : ℝ) = z ∧ σ y = y

theorem RealFullFix.forget {T : Set ℝ} (h : RealFullFix T e) : RealFull e := by
  obtain ⟨L,s,hs,hi,h⟩ := h
  refine ⟨L,s,hs,hi,fun π => ?_⟩
  obtain ⟨σ,hσ,_⟩ := h π
  exact ⟨σ,hσ⟩

theorem RealFullFix.mono {T U : Set ℝ} (h : RealFullFix T e) (hl : U ⊆ T) : RealFullFix U e := by
  obtain ⟨L,s,hs,hi,h⟩ := h
  refine ⟨L,s,hs,hi,fun π => ?_⟩
  obtain ⟨σ,hσ,hf⟩ := h π
  exact ⟨σ,hσ,fun z hz => hf z (hl hz)⟩

theorem RealFull.injective (h : RealFull e) : Function.Injective e := by
  obtain ⟨L,s,hs,hi,_⟩ := h
  intro i j hij
  exact hi (Subtype.ext (by rw [hs,hs,hij]))

theorem RealFull.difference_injective (h : RealFull e)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (heq : e i - e j = e k - e l) : i = k ∧ j = l := by
  obtain ⟨L,s,hs,hi,hf⟩ := h
  apply hf.difference_injective hi hij hkl
  apply Subtype.ext
  change (s i : ℝ) - (s j : ℝ) = (s k : ℝ) - (s l : ℝ)
  simp only [hs,heq]

theorem RealFull.gaps [Finite ι] [Finite J] (h : RealFull e)
    {f g : Option J → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (ha : AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none))) :
    AlgebraicIndependent ℚ (fun j => e (g (some j)) - e (g none)) := by
  obtain ⟨L,s,hs,_,hfull⟩ := h
  let t : L →ₐ[ℚ] ℝ := { L.subtype with commutes' := by intro q; simp }
  have he (u : Option J → ι) : (fun j => e (u (some j)) - e (u none)) =
      t ∘ (fun j => s (u (some j)) - s (u none)) := by
    funext j
    change _ = (s (u (some j)) : ℝ) - (s (u none) : ℝ)
    rw [hs,hs]
  have ht : Function.Injective t := Subtype.val_injective
  rw [he f,t.algebraicIndependent_iff ht] at ha
  rw [he g,t.algebraicIndependent_iff ht]
  exact hfull.gaps hf hg ha

variable {R U V J' : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing U] [IsDomain U] [IsIntegrallyClosed U] [CharZero U]
    [CommRing V] [IsDomain V] [Fintype J] [Fintype J']
    {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) R} {a b : J → Fin (n+1)}
    {a' b' : J' → Fin (n+1)} {φ χ : R →+* U}

theorem real_full_fix_of_axes (H : Axis M a b φ) (G : Axis M a' b' χ)
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (δ : R →+* V) (d : Fin (n+1) → V) (hd : δ.mapMatrix M = diagonal d)
    (hi : Function.Injective d) (hφ : RingHom.ker φ ≤ RingHom.ker δ)
    (hχ : RingHom.ker χ ≤ RingHom.ker δ)
    (f : R →+* ℝ) (hf : Function.Injective f)
    (r : Fin (n+1) → ℝ) (hp : (f.mapMatrix M).charpoly = ∏ i, (X - C (r i))) :
    RealFullFix (Set.range f) r := by
  let K := FractionRing R
  let t : K →+* ℝ := IsFractionRing.lift hf
  let _ : Algebra K ℝ := t.toAlgebra
  have : CharZero K := RingHom.charZero t
  have ht : (algebraMap K ℝ).comp (algebraMap R K) = f := by
    ext x
    exact IsFractionRing.lift_algebraMap hf x
  let p := M.charpoly.map (algebraMap R K)
  have hp' : p.map (algebraMap K ℝ) = ∏ i, (X - C (r i)) := by
    rw [show p = _ from rfl,Polynomial.map_map,ht,← charpoly_map]
    exact hp
  have hs : (p.map (algebraMap K ℝ)).Splits := by
    rw [hp']
    exact Splits.prod fun i _ => Splits.X_sub_C _
  let L := IntermediateField.adjoin K (p.rootSet ℝ)
  have : IsSplittingField K L p := IntermediateField.adjoin_rootSet_isSplittingField hs
  have : Normal K L := Normal.of_isSplittingField p
  have : IsGalois K L := {}
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L p
  have hr : ∀ i, r i ∈ L := by
    intro i
    apply IntermediateField.subset_adjoin K (p.rootSet ℝ)
    have hpn : p ≠ 0 := (M.charpoly_monic.map _).ne_zero
    rw [mem_rootSet_of_ne hpn,aeval_def,eval₂_eq_eval_map,hp',eval_product]
    exact ⟨i,rfl⟩
  let s : Fin (n+1) → L := fun i => ⟨r i,hr i⟩
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have hq : M.charpoly.map (algebraMap R L) = ∏ i, (X - C (s i)) := by
    apply Polynomial.map_injective L.val.toRingHom L.val.injective
    rw [IsScalarTower.algebraMap_eq R K L,← Polynomial.map_map (algebraMap R K) (algebraMap K L) M.charpoly,
      Polynomial.map_map (f := algebraMap K L),Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C]
    have he : L.val.toRingHom.comp (algebraMap K L) = algebraMap K ℝ := by
      ext x
      exact L.val.commutes x
    rw [he]
    exact hp'
  obtain ⟨hi',hall⟩ := full_of_axes (K := K) H G hc δ d hd hi hφ hχ s hq
  refine ⟨L.toSubfield,s,fun _ => rfl,hi',?_⟩
  intro π
  obtain ⟨σ,hσ⟩ := hall π
  refine ⟨{ σ.toRingEquiv with commutes' := fun q => σ.toRingEquiv.toRingHom.map_rat_algebraMap q },hσ,?_⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨algebraMap K L (algebraMap R K z), RingHom.congr_fun ht z,σ.commutes _⟩

theorem real_full_of_axes (H : Axis M a b φ) (G : Axis M a' b' χ)
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (δ : R →+* V) (d : Fin (n+1) → V) (hd : δ.mapMatrix M = diagonal d)
    (hi : Function.Injective d) (hφ : RingHom.ker φ ≤ RingHom.ker δ)
    (hχ : RingHom.ker χ ≤ RingHom.ker δ)
    (f : R →+* ℝ) (hf : Function.Injective f)
    (r : Fin (n+1) → ℝ) (hp : (f.mapMatrix M).charpoly = ∏ i, (X - C (r i))) :
    RealFull r := by
  exact (real_full_fix_of_axes H G hc δ d hd hi hφ hχ f hf r hp).forget

end SynchronousBinary.Tsirelson.Permute
