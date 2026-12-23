import SynchronousBinary.Four.Approximation.FourWordAlgebra

/-! Homogeneous components of the genuine quadratic algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
variable {K : Type*} [Field K]

def degreePart (k : ℕ) : FormalWords K →ₗ[K] FormalWords K where
  toFun p := p.filter (fun w => w.length=k)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

@[simp] theorem degreePart_single (k : ℕ) (w : List (Fin 4)) (r : K) :
    degreePart k (Finsupp.single w r) = if w.length=k then Finsupp.single w r else 0 := by
  by_cases h : w.length=k <;> simp [degreePart,h]

@[simp] theorem degreePart_letter (k : ℕ) (w : List (Fin 4)) :
    degreePart k (letterWord K w) = if w.length=k then letterWord K w else 0 :=
  degreePart_single k w 1

theorem degreePart_mem (k : ℕ) (p : FormalWords K) :
    degreePart k p ∈ homogeneousSpace K k := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simpa only [map_add] using Submodule.add_mem _ hp hq
  | single w r =>
    rw [degreePart_single]
    split_ifs with h
    · have hm : letterWord K w ∈ homogeneousSpace K k :=
        Submodule.subset_span ⟨w,h,rfl⟩
      simpa [letterWord] using Submodule.smul_mem (homogeneousSpace K k) r hm
    · exact Submodule.zero_mem _

theorem degreePart_on_homogeneous {j : ℕ} {p : FormalWords K}
    (hp : p ∈ homogeneousSpace K j) (k : ℕ) :
    degreePart k p = if j=k then p else 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,hw,rfl⟩ := hp
    simp [hw]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add,hp,hq]; split_ifs <;> simp
  | smul r p _ hp => rw [map_smul,hp]; split_ifs <;> simp

theorem degreePart_allRelations (c : Fin 4 → Fin 4 → K) (k : ℕ) :
    (allRelations c).map (degreePart k) ≤ relationSpace c k := by
  rw [allRelations,Submodule.map_iSup]
  apply iSup_le
  intro j
  rintro _ ⟨p,hp,rfl⟩
  rw [degreePart_on_homogeneous (relationSpace_le_homogeneous c j hp) k]
  split_ifs with h
  · subst j
    exact hp
  · exact Submodule.zero_mem _

theorem allRelations_inf_homogeneous (c : Fin 4 → Fin 4 → K) (k : ℕ) :
    allRelations c ⊓ homogeneousSpace K k = relationSpace c k := by
  apply le_antisymm
  · intro p hp
    have h := degreePart_allRelations c k (Submodule.mem_map.mpr ⟨p,hp.1,rfl⟩)
    simpa [degreePart_on_homogeneous hp.2 k] using h
  · intro p hp
    exact ⟨le_iSup (relationSpace c) k hp,relationSpace_le_homogeneous c k hp⟩

def project (c : Fin 4 → Fin 4 → K) : FormalWords K →ₗ[K] QuadraticAlgebra c :=
  (quotientMap c).toLinearMap.comp coefficients.symm.toLinearMap

@[simp] theorem project_eq_zero (c : Fin 4 → Fin 4 → K) (p : FormalWords K) :
    project c p = 0 ↔ p ∈ allRelations c := by
  simp [project]

theorem project_surjective (c : Fin 4 → Fin 4 → K) : Function.Surjective (project c) :=
  ((quadraticIdeal c).ringCon.mkₐ_surjective (α := K)).comp
    (coefficients (K := K)).symm.surjective

def universalDegree (c : Fin 4 → Fin 4 → K) (k : ℕ) : Submodule K (QuadraticAlgebra c) :=
  (homogeneousSpace K k).map (project c)

theorem homogeneous_project_ker (c : Fin 4 → Fin 4 → K) (k : ℕ) :
    LinearMap.ker ((project c).comp (homogeneousSpace K k).subtype) = degreeRelations c k := by
  ext p
  change project c p.val=0 ↔ p.val ∈ relationSpace c k
  rw [project_eq_zero]
  constructor
  · intro h
    exact (allRelations_inf_homogeneous c k).le ⟨h,p.property⟩
  · exact fun h => le_iSup (relationSpace c) k h

section Field
variable {F : Type*} [Field F]

instance universalDegree_finiteDimensional (c : Fin 4 → Fin 4 → F) (k : ℕ) :
    FiniteDimensional F (universalDegree c k) :=
  Module.Finite.map (homogeneousSpace F k) (project c)

theorem degreeQuotient_finrank_universal (c : Fin 4 → Fin 4 → F) (k : ℕ) :
    Module.finrank F (DegreeQuotient c k) = Module.finrank F (universalDegree c k) := by
  let f := (project c).comp (homogeneousSpace F k).subtype
  have h := f.quotKerEquivRange.finrank_eq
  have hk : LinearMap.ker f = degreeRelations c k := homogeneous_project_ker c k
  have hr : LinearMap.range f = universalDegree c k := by
    simp only [f,LinearMap.range_comp,Submodule.range_subtype,universalDegree]
  rw [hk,hr] at h
  exact h

end Field

end SynchronousBinary.FourGraded
