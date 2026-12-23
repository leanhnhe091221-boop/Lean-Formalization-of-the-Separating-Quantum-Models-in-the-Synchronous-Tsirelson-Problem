import SynchronousBinary.Four.Approximation.FourGraded

/-! From the actual successive word quotients to filtered dimension bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

instance wordSpace_finiteDimensional {N : ℕ} (P : Fin N → A) (n : ℕ) :
    FiniteDimensional K (wordSpace (K := K) P n) := by
  apply FiniteDimensional.span_of_finite
  have he : {a : A | ∃ w : List (Fin N), w.length ≤ n ∧ a=wordValue P w} =
      Set.range (fun t : (j : Fin (n+1)) × List.Vector (Fin N) j.val => wordValue P t.2.val) := by
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨⟨w.length,by omega⟩,⟨w,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨j,w⟩,rfl⟩
      exact ⟨w.val,by have := w.property; have := j.isLt; omega,rfl⟩
  rw [he]
  exact Set.finite_range _

theorem wordSpace_mono (P : Fin 4 → A) {m n : ℕ} (h : m ≤ n) :
    wordSpace (K := K) P m ≤ wordSpace P n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact Submodule.subset_span ⟨w,hw.trans h,rfl⟩

theorem wordSpace_zero_finrank_le (P : Fin 4 → A) :
    Module.finrank K (wordSpace (K := K) P 0) ≤ 1 := by
  have he : wordSpace (K := K) P 0 = Submodule.span K ({1} : Set A) := by
    unfold wordSpace
    congr 1
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw0 : w=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hw0,wordValue]
    · intro ha
      refine ⟨[],by simp, ?_⟩
      simpa [wordValue] using ha
  rw [he]
  simpa using finrank_span_le_card (R := K) ({1} : Set A)

theorem wordSpace_succ_finrank (P : Fin 4 → A) (n : ℕ) :
    Module.finrank K (wordSpace (K := K) P (n+1)) =
      Module.finrank K (newDirections (K := K) P n) +
        Module.finrank K (wordSpace (K := K) P n) := by
  let S := wordSpace (K := K) P n
  let T := wordSpace (K := K) P (n+1)
  let f : T →ₗ[K] (A ⧸ S) := S.mkQ.comp T.subtype
  have hr : LinearMap.range f = newDirections (K := K) P n := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, newDirections, S, T]
  have hk : LinearMap.ker f = S.comap T.subtype := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have he := Submodule.comap_equiv_self_of_inj_of_le (f := T.subtype)
    T.injective_subtype (show S ≤ LinearMap.range T.subtype by
      rw [Submodule.range_subtype]
      exact wordSpace_mono P (Nat.le_succ n))
  have hd := LinearMap.finrank_range_add_finrank_ker (K := K) f
  rw [hr,hk,he.finrank_eq] at hd
  exact hd.symm

/-- Summing the graded comparison bounds the original projection filtration. -/
theorem filtered_dimension_le (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (c : Fin 4 → Fin 4 → K) (hc : ∀ i, Commute (P i) (∑ j, c i j • P j))
    (n : ℕ) :
    Module.finrank K (wordSpace (K := K) P n) ≤
      1 + ∑ j ∈ Finset.range n, Module.finrank K (DegreeQuotient c (j+1)) := by
  induction n with
  | zero => simpa using wordSpace_zero_finrank_le (K := K) P
  | succ n ih =>
    have h := associated_graded_dimension_le P hP c hc n
    rw [wordSpace_succ_finrank]
    rw [Finset.sum_range_succ]
    omega

end SynchronousBinary.FourGraded
