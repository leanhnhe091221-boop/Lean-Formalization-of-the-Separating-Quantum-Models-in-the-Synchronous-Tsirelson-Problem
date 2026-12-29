import SynchronousBinary.Tsirelson.PermuteMatrix

/-! Match all roots with their diagonal labels in one residue field.
The same labeling works for each of the two alternating block families. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv Polynomial Matrix
set_option maxHeartbeats 1200000

variable {R S U ι : Type*} [CommRing R] [CommRing S] [CommRing U]
    [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
theorem eval_product [IsDomain S] (r : ι → S) (x : S) :
    (∏ i, (X - C (r i))).eval x = 0 ↔ ∃ i, x = r i := by
  simp [eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem charpoly_factors_map {M : Matrix ι ι R} {r : ι → R}
    (hp : M.charpoly = ∏ i, (X - C (r i))) (f : R →+* S) :
    (f.mapMatrix M).charpoly = ∏ i, (X - C (f (r i))) := by
  rw [RingHom.mapMatrix_apply,charpoly_map,hp]
  simp [Polynomial.map_prod]

theorem labels [IsDomain U] {M : Matrix ι ι S} {r : ι → S} (f : S →+* U)
    (hp : M.charpoly = ∏ i, (X - C (r i)))
    (d : ι → U) (hd : f.mapMatrix M = diagonal d) (hi : Function.Injective d) :
    ∃ π : Perm ι, ∀ i, f (r (π i)) = d i := by
  have he := charpoly_factors_map hp f
  rw [hd,charpoly_diagonal] at he
  have h : ∀ i, ∃ j, d i = f (r j) := by
    intro i
    rw [← eval_product (fun k => f (r k)),← he,eval_product]
    exact ⟨i,rfl⟩
  choose t ht using h
  have hi' : Function.Injective t :=
    fun i j hij => hi (by rw [ht i,ht j,hij])
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi'),fun i => (ht i).symm⟩

variable [Algebra R S] [IsDomain S]

theorem closed_roots {M : Matrix ι ι R} {r : ι → S}
    (hp : ((algebraMap R S).mapMatrix M).charpoly = ∏ i, (X - C (r i)))
    (σ : S ≃ₐ[R] S) (i : ι) : ∃ j, σ (r i) = r j := by
  let f := σ.toRingEquiv.toRingHom
  have he : f.mapMatrix ((algebraMap R S).mapMatrix M) = (algebraMap R S).mapMatrix M := by
    ext k l
    exact σ.commutes _
  have h := charpoly_factors_map hp f
  rw [he,hp] at h
  rw [← eval_product,h,eval_product]
  exact ⟨i,rfl⟩

omit [IsDomain S] in
theorem label_roots {M : Matrix ι ι R} {r : ι → S}
    (hp : ((algebraMap R S).mapMatrix M).charpoly = ∏ i, (X - C (r i)))
    (δ : R →+* U) (d : ι → U) (hd : δ.mapMatrix M = diagonal d)
    (hi : Function.Injective d) (D : Ideal S) [D.IsPrime] [D.LiesOver (RingHom.ker δ)] :
    ∃ π : Perm ι,
      ((algebraMap R S).mapMatrix M).charpoly = (∏ i, (X - C (r (π i)))) ∧
      Function.Injective (fun i => Ideal.Quotient.mk D (r (π i))) ∧
      (Ideal.Quotient.mk D).mapMatrix ((algebraMap R S).mapMatrix M) =
        diagonal (fun i => Ideal.Quotient.mk D (r (π i))) := by
  let g := fun i => Ideal.Quotient.mk D (algebraMap R S (M i i))
  have hx : ∀ t : R, Ideal.Quotient.mk D (algebraMap R S t) = 0 ↔ δ t = 0 := by
    intro t
    rw [Ideal.Quotient.eq_zero_iff_mem,← RingHom.mem_ker,D.over_def (RingHom.ker δ)]
    rfl
  have hy : ∀ i, δ (M i i) = d i := by
    intro i
    change δ.mapMatrix M i i = _
    rw [hd,diagonal_apply_eq]
  have hgi : Function.Injective g := by
    intro i j he
    apply hi
    rw [← hy,← hy,← sub_eq_zero,← map_sub,← hx,map_sub,map_sub]
    exact sub_eq_zero.mpr he
  have hg : (Ideal.Quotient.mk D).mapMatrix ((algebraMap R S).mapMatrix M) =
      diagonal g := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      rfl
    rw [diagonal_apply_ne _ hij]
    apply (hx _).mpr
    change δ.mapMatrix M i j = 0
    rw [hd,diagonal_apply_ne _ hij]
  obtain ⟨π,hπ⟩ := labels (Ideal.Quotient.mk D) hp g hg hgi
  refine ⟨π,?_,?_,?_⟩
  · rw [hp,← Equiv.prod_comp π (fun i => (X - C (r i)))]
  · simp_rw [hπ]
    exact hgi
  · simp_rw [hπ]
    exact hg

end SynchronousBinary.Tsirelson.Permute
