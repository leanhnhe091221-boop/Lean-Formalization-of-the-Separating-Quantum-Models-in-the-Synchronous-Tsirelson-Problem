import SynchronousBinary.Tsirelson.PermuteReal
import SynchronousBinary.Tsirelson.PermuteGrid
import SynchronousBinary.Tsirelson.PermuteRay

/-! Rational relations for the unused sum propagate along every
permutation and rational rescaling of the spectrum. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial Finset
set_option maxHeartbeats 1200000

variable {ι L K : Type*} [Fintype ι] [Field L] [Field K] [CharZero L] [CharZero K]

def SumRel (e : ι → L) (f : Option (Fin 8) → ι) (P Q : MvPolynomial (Fin 8) ℚ) : Prop :=
  aeval (reciprocal e f) P = ((∏ i, reciprocal e f i) * unusedSum e f) *
    aeval (reciprocal e f) Q

variable {e : ι → L} {f : Option (Fin 8) → ι} {P Q : MvPolynomial (Fin 8) ℚ}

theorem sumRel_map (φ : L →ₐ[ℚ] K) :
    SumRel (fun i => φ (e i)) f P Q ↔ SumRel e f P Q := by
  unfold SumRel
  have hi : Function.Injective (fun t => φ t) := φ.injective
  rw [← hi.eq_iff]
  simp only [comp_aeval_apply,map_mul,map_prod,reciprocal,unusedSum,totalGap,
    map_sub,map_sum,map_inv₀]
  rfl

theorem SumRel.permute (h : SumRel e f P Q) (π : Equiv.Perm ι)
    (σ : L ≃ₐ[ℚ] L) (hσ : ∀ i, σ (e i) = e (π i)) : SumRel e (π ∘ f) P Q := by
  have h' := (sumRel_map σ.toAlgHom).mpr h
  have he : (fun i => σ.toAlgHom (e i)) = e ∘ π := by
    funext i
    exact hσ i
  rw [he] at h'
  have ht : totalGap (e ∘ π) (f none) = totalGap e (π (f none)) :=
    Equiv.sum_comp π (fun i => e i - e (π (f none)))
  unfold SumRel unusedSum at *
  rw [ht] at h'
  exact h'

variable {r : ι → ℝ}

theorem sumRel_lift {B : Subfield ℝ} (s : ι → B) (hs : ∀ i, (s i : ℝ) = r i) :
    SumRel s f P Q ↔ SumRel r f P Q := by
  let φ : B →ₐ[ℚ] ℝ := { B.subtype with commutes' := by intro q; simp }
  have he : (fun i => φ (s i)) = r := _root_.funext hs
  rw [← sumRel_map φ,he]

theorem RealFull.sumRel (h : RealFull r) (hf : Function.Injective f) (hr : SumRel r f P Q)
    (g : Option (Fin 8) → ι) (hg : Function.Injective g) : SumRel r g P Q := by
  obtain ⟨B,s,hs,_,hall⟩ := h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  obtain ⟨σ,hσ⟩ := hall π
  have hm := ((sumRel_lift s hs).mpr hr).permute π σ hσ
  rw [show π ∘ f = g from _root_.funext hπ] at hm
  exact (sumRel_lift s hs).mp hm

def ScaleStable (r : ι → ℝ) : Prop :=
  ∀ t : ℚ, t ≠ 0 → ∃ B : Subfield ℝ, ∃ s : ι → B,
    (∀ i, (s i : ℝ) = r i) ∧ ∃ σ : B ≃ₐ[ℚ] B, ∀ i, σ (s i) = (t : B) * s i

theorem ScaleStable.sumRel (hs : ScaleStable r) (hr : SumRel r f P Q)
    (t : ℚ) (ht : t ≠ 0) : SumRel (fun i => (t : ℝ) * r i) f P Q := by
  obtain ⟨B,s,he,σ,hσ⟩ := hs t ht
  have h' := (sumRel_map σ.toAlgHom).mpr ((sumRel_lift s he).mpr hr)
  refine (sumRel_lift _ ?_).mp h'
  intro i
  change (σ (s i) : ℝ) = (t : ℝ) * r i
  rw [hσ]
  simp [he]

theorem ScaleStable.components (hs : ScaleStable r) (hr : SumRel r f P Q) (k : ℕ) :
    SumRel r f (homogeneousComponent (k+7) P) (homogeneousComponent k Q) := by
  apply ray_component
  intro t ht
  have h' := hs.sumRel hr t⁻¹ (inv_ne_zero ht)
  let s := fun i => (t : ℝ)⁻¹ * r i
  have he : reciprocal s f = fun j => reciprocal r f j * t := by
    funext j
    simp only [reciprocal,s,← mul_sub,mul_inv_rev,inv_inv]
  have hu : unusedSum s f = (t : ℝ)⁻¹ * unusedSum r f := by
    simp only [unusedSum,totalGap,s,mul_sub,mul_sum]

  unfold SumRel at h'
  rw [Rat.cast_inv] at h'
  change aeval (reciprocal s f) P = ((∏ i, reciprocal s f i) * unusedSum s f) *
    aeval (reciprocal s f) Q at h'
  rw [he,hu,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h'
  rw [h']
  have htn : (t : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ht
  field_simp

end SynchronousBinary.Tsirelson.Permute

namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial
variable {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {f : Option (Fin 8) → ι} {P Q : MvPolynomial (Fin 8) ℚ}

/-- The degree obstruction does not require prior reduction of the fraction. -/
theorem RealFull.unused_degree (hr : RealFull r) (hn : 81 ≤ Fintype.card ι)
    (hs : ScaleStable r) (hf : Function.Injective f) (hq : Q ≠ 0)
    (h : SumRel r f P Q) : 2 ≤ Q.totalDegree := by
  by_contra! hsmall
  obtain ⟨k,hk,hne⟩ : ∃ k, k ≤ 1 ∧ homogeneousComponent k Q ≠ 0 := by
    by_contra! hz
    apply hq
    rw [← sum_homogeneousComponent Q]
    apply Finset.sum_eq_zero
    intro j hj
    exact hz j (by have := Finset.mem_range.mp hj; omega)
  let p := homogeneousComponent (k+7) P
  let q := homogeneousComponent k Q
  let φ := algebraMap ℚ ℝ
  have hm (A : MvPolynomial (Fin 8) ℚ) : (map φ A).totalDegree = A.totalDegree := by
    simp only [totalDegree,support_map_of_injective A φ.injective]
  apply no_low_identity r hr.injective hn (map φ p) (map φ q)
  · rw [hm]
    exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans (by omega)
  · rw [hm]
    exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans hk
  · exact fun he => hne (map_injective φ φ.injective (he.trans (map_zero _).symm))
  · intro g hg
    rw [eval_map,eval_map]
    exact hs.components (hr.sumRel hf h g hg) k

end SynchronousBinary.Tsirelson.Permute
