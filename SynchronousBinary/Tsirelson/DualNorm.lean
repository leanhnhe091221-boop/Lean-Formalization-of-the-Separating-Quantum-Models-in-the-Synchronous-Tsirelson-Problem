import SynchronousBinary.Tsirelson.DualOrdered

/-! §16.3. The matched law controls the operator norm by faithfulness.
The affine pullback of the law of the sum has exactly the model clusters. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter


variable {A V : Type*} [CStarAlgebra A] [CStarAlgebra V]

theorem affine_sa {X : V} (hx : IsSelfAdjoint X) (a b : ℝ) :
    IsSelfAdjoint (affine a b X) := by
  simp only [affine, IsSelfAdjoint, star_add, star_smul, Complex.star_def,
    Complex.conj_ofReal, star_one, hx.star_eq]

theorem unshift_sa {X : V} (hx : IsSelfAdjoint X) (a b : ℝ) :
    IsSelfAdjoint (unshift a b X) := affine_sa hx _ _

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder V] [StarOrderedRing V]
  (τ : A →ₚ[ℂ] ℂ) (θ : V →ₚ[ℂ] ℂ)

theorem mixture_norm (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    {D : Ix → A} {X : V} (hD : ∀ i, IsSelfAdjoint (D i)) (hx : IsSelfAdjoint X)
    (hm : Mixture τ θ D X) : ‖X‖ ≤ ‖D‖ := by
  let g : ℝ → ℝ := fun x => max (-‖D‖) (min ‖D‖ x)
  let f (x : ℝ) := g x - x
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have he (i : Ix) : cfc (fun t => f t ^ 2) (D i) = 0 := by
    apply norm_le_zero_iff.mp
    apply norm_cfc_le le_rfl
    intro x hx'
    obtain ⟨ha,hb⟩ := real_spectrum_subset _ (norm_le_pi_norm D i) hx'
    simp [f,g,min_eq_right hb,max_eq_right ha]
  have ha := mixture_cfc τ θ hτ hθ hD hx hm (fun t => f t ^ 2) (by fun_prop)
  simp only [he,map_zero,Complex.zero_re,Finset.sum_const_zero] at ha
  have hc : cfc f X = 0 := by
    apply faith
    apply Complex.ext
    · rw [IsSelfAdjoint.cfc.star_eq, ← sq, ← cfc_pow f 2 X hf.continuousOn hx]
      exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
    · exact (Complex.nonneg_iff.mp (θ.map_nonneg (star_mul_self_nonneg _))).2.symm
  unfold f at hc
  rw [cfc_sub g (fun x => x) X,cfc_id' _ _ hx,sub_eq_zero] at hc
  rw [← hc]
  apply norm_cfc_le (norm_nonneg _)
  intro x _
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (norm_nonneg _)) (min_le_left _ _)⟩

omit [StarOrderedRing A] [StarOrderedRing V] in
theorem affine_pullback {W : Type*} [CStarAlgebra W] [PartialOrder W]
    (ρ : W →ₚ[ℂ] ℂ)
    {D : Ix → A} {X : V} (hm : Mixture τ θ D X)
    {b t : ℝ} (ht : 0 < t) {Y : W}
    (hl : ∀ k : ℕ, (ρ (Y ^ k)).re = (θ (affine b t X ^ k)).re) :
    Mixture τ ρ D (unshift b t Y) := by
  intro k
  have he : (ρ (unshift b t Y ^ k)).re = (θ (unshift b t (affine b t X) ^ k)).re :=
    affine_law ρ.toLinearMap θ.toLinearMap _ _ hl k
  rw [he,unshift_shift b t ht,hm]

end SynchronousBinary.Tsirelson.Dual.Clusters
