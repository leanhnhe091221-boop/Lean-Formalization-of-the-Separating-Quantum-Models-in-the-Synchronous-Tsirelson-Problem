import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.NormNum

/-! Appendix A.1. Independent square classes give independent sign changes
of chosen square roots in any finite Galois extension containing them.
In particular the automorphisms fix the entire base field. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
  [IsGalois K L] [FiniteDimensional K L]
variable {ι : Type*}

omit [CharZero K] [IsGalois K L] [FiniteDimensional K L] in
theorem conjugate_sign {a : K} {z : L} (h : z^2 = algebraMap K L a) (σ : L ≃ₐ[K] L) :
    σ z = z ∨ σ z = -z := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, h, σ.commutes]

/-- A square root of a nonsquare has vanishing sum over its conjugates. -/
theorem sum_root_zero [Fintype (L ≃ₐ[K] L)] {a : K} {z : L}
    (h : z^2 = algebraMap K L a) (ha : ¬ IsSquare a) :
    (∑ σ : L ≃ₐ[K] L, σ z) = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hm : ∃ σ : L ≃ₐ[K] L, σ z ≠ z := by
    by_contra! he
    obtain ⟨b,hb⟩ : z ∈ Set.range (algebraMap K L) :=
      (IsGalois.mem_range_algebraMap_iff_fixed z).mpr he
    apply ha
    refine ⟨b,(algebraMap K L).injective ?_⟩
    rw [map_mul,hb,← sq,h]
  obtain ⟨σ,hσ⟩ := hm
  have hneg := (conjugate_sign h σ).resolve_left hσ
  have he : (∑ ρ : L ≃ₐ[K] L, ρ z) = -(∑ ρ : L ≃ₐ[K] L, ρ z) := by
    calc
      _ = ∑ ρ : L ≃ₐ[K] L, ρ (σ z) :=
        (Equiv.sum_comp (Equiv.mulRight σ) (fun ρ => ρ z)).symm
      _ = _ := by simp only [hneg,map_neg,Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (show (2:L) * (∑ ρ : L ≃ₐ[K] L, ρ z) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left (by norm_num)

variable [Fintype ι]

/-- Any two choices of the roots form conjugate families. In the expansion
of the product only the empty subset survives summation over the group. -/
theorem conjugate_family (p : ι → K) (r v : ι → L)
    (hr : ∀ i, r i ^ 2 = algebraMap K L (p i))
    (hv : ∀ i, v i ^ 2 = algebraMap K L (p i))
    (hn : ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, p i)) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (r i) = v i := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have hzero (s : Finset ι) (hs : s.Nonempty) :
      (∑ σ : L ≃ₐ[K] L, ∏ i ∈ s, σ (r i)) = 0 := by
    simp_rw [← map_prod]
    apply sum_root_zero _ (hn s hs)
    rw [← Finset.prod_pow, map_prod]
    exact Finset.prod_congr rfl fun i _ => hr i
  have hv0 (i : ι) : v i ≠ 0 := by
    intro he
    have h := hv i
    rw [he,zero_pow (by decide : 2 ≠ 0)] at h
    have hp : p i = 0 := (algebraMap K L).injective (h.symm.trans (map_zero _).symm)
    exact hn {i} (Finset.singleton_nonempty _) (by simp [hp])
  have hsum : (∑ σ : L ≃ₐ[K] L, ∏ i, (σ (r i) + v i)) =
      (Fintype.card (L ≃ₐ[K] L) : L) * ∏ i, v i := by
    have expand (σ : L ≃ₐ[K] L) := Fintype.prod_add (fun i => σ (r i)) v
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.sum_eq_single ∅]
    · simp [nsmul_eq_mul]
    · intro s _ hs
      rw [← Finset.sum_mul,hzero s (Finset.nonempty_iff_ne_empty.mpr hs),zero_mul]
    · simp
  have hne : (∑ σ : L ≃ₐ[K] L, ∏ i, (σ (r i) + v i)) ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => hv0 i)
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨σ,fun i => ?_⟩
  have he : σ (r i)^2 = v i ^ 2 := by rw [← map_pow,hr,σ.commutes,hv]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right fun h =>
    (Finset.prod_ne_zero_iff.mp hσ i (Finset.mem_univ i)) (by rw [h,neg_add_cancel])

theorem flip (p : ι → K) (r : ι → L)
    (hr : ∀ i, r i ^ 2 = algebraMap K L (p i))
    (hn : ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, p i)) (i : ι) :
    ∃ σ : L ≃ₐ[K] L, σ (r i) = -r i ∧ ∀ j, j ≠ i → σ (r j) = r j := by
  classical
  let v := fun j => if j = i then -r j else r j
  have hv (j) : v j ^ 2 = algebraMap K L (p j) := by
    unfold v
    split <;> simp [hr]
  obtain ⟨σ,hσ⟩ := conjugate_family p r v hr hv hn
  exact ⟨σ,by simpa [v] using hσ i,fun j hj => by simpa [v,hj] using hσ j⟩

end SynchronousBinary.Tsirelson.Permute
