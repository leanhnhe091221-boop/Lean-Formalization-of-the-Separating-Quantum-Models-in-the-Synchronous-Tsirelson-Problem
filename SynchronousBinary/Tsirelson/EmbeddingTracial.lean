import SynchronousBinary.Tsirelson.EmbeddingWave

/-! §12.2. Diagonal blocks of a tracial amplification. The same
commutator elimination works for arbitrary auxiliary von Neumann algebras. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis
open scoped ComplexOrder CStarAlgebra
variable {d : ℕ} {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ)
    (p : B ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) A)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)

def diagonal : (Fin d → A) →⋆ₐ[ℂ] B :=
  let diag : (Fin d → A) →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) A :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' := fun X => (Matrix.diagonal_conjTranspose X).symm }
  p.symm.toStarAlgHom.comp diag

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem diagonal_apply (D : Fin d → A) : p (diagonal p D) = Matrix.diagonal D := by
  exact p.apply_symm_apply (Matrix.diagonal D)

theorem diag_nonneg {X : B} (h : 0 ≤ X) (j : Fin d) : 0 ≤ p X j j := by
  have hr : X = star (CFC.sqrt X) * CFC.sqrt X := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self X h]
  rw [hr,map_mul,map_star,Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem diag_sa {X : B} (h : IsSelfAdjoint X) (j : Fin d) : IsSelfAdjoint (p X j j) := by
  rw [IsSelfAdjoint,← Matrix.star_apply,← map_star,h.star_eq]

theorem diag_range (s : Fin d → ℝ) (t : ℝ) (H X : B)
    (he : p H = Matrix.diagonal (fun i => s i • (1 : A)))
    (hl : 0 ≤ H + t • X) (hu : H + t • X ≤ (4:ℝ) • (1 : B)) (i : Fin d) :
    spectrum ℝ (s i • (1 : A) + t • p X i i) ⊆ Set.Icc (0:ℝ) 4 := by
  have h1 := diag_nonneg p hl i
  have h2 := diag_nonneg p (sub_nonneg.mpr hu) i
  simp only [map_add,map_sub,← Complex.coe_smul,map_smul,map_one,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,he,Matrix.diagonal_apply_eq] at h1 h2
  simp only [Complex.coe_smul] at h1 h2
  have hspec := (cfc_le_algebraMap_iff (fun x : ℝ => x) 4 _ (by fun_prop) h1.isSelfAdjoint).mp
    (by rw [cfc_id' ℝ _ h1.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]; exact sub_nonneg.mp h2)
  exact fun _ hx => ⟨spectrum_nonneg_of_nonneg h1 hx,hspec _ hx⟩

include hdec in
omit [StarOrderedRing A] [StarOrderedRing B] in
theorem diagonal_cfc (D : Fin d → A) (hx : ∀ i, IsSelfAdjoint (D i))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (d:ℝ) * (τ (cfc f (diagonal p D))).re = ∑ i, (θ (cfc f (D i))).re := by
  have h : IsSelfAdjoint D := funext fun i => (hx i).star_eq
  rw [← (diagonal p).map_cfc f D hf.continuousOn (map_continuous _) h (h.map _),
    cfc_map_pi (S := ℂ) f D hf.continuousOn h hx,hdec,diagonal_apply]
  simp

include hdec in
theorem diag_energy (X : B) :
    (d : ℝ) * ‖τ.toPreGNS X‖^2 = ∑ i, ∑ j, ‖θ.toPreGNS (p X j i)‖^2 := by
  change (d:ℝ) * Rigid.LinearRepair.sq τ X = ∑ i, ∑ j, Rigid.LinearRepair.sq θ (p X j i)
  simp only [Rigid.LinearRepair.sq_trace,Rigid.LinearRepair.tr,hdec,map_mul,map_star,
    Matrix.mul_apply,Matrix.star_apply,map_sum,Complex.re_sum]

include hdec in
theorem diag_bound (X : B) (i : Fin d) :
    ‖θ.toPreGNS (p X i i)‖^2 ≤ (d:ℝ) * ‖τ.toPreGNS X‖^2 := by
  rw [diag_energy θ τ p hdec]
  exact (Finset.single_le_sum (f := fun j => ‖θ.toPreGNS (p X j i)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖θ.toPreGNS (p X j i)‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

def skewAmplified (s : Fin d → ℝ) (Z : B) : B :=
  p.symm (Matrix.of fun i j => ((s i - s j)⁻¹ : ℝ) • p Z i j)

section Skew
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem skewAmplified_star (s : Fin d → ℝ) (Z : B) (hZ : IsSelfAdjoint Z) :
    star (skewAmplified p s Z) = -skewAmplified p s Z := by
  refine p.injective (show p _ = p _ from ?_)
  rw [map_star,map_neg,skewAmplified,p.apply_symm_apply]
  ext i j
  rw [Matrix.star_apply,Matrix.of_apply,star_smul,star_trivial,← Matrix.star_apply,
    ← map_star,hZ.star_eq,Matrix.neg_apply,Matrix.of_apply,← neg_sub (s i), inv_neg, neg_smul]

theorem skewAmplified_cancel (s : Fin d → ℝ) (hi : Function.Injective s) (H Z : B)
    (he : p H = Matrix.diagonal (fun i => s i • (1 : A))) :
    Z + (skewAmplified p s Z * H - H * skewAmplified p s Z) =
      diagonal p (fun i => p Z i i) := by
  refine p.injective (show p _ = p _ from ?_)
  rw [map_add,map_sub,map_mul,map_mul,he,skewAmplified,p.apply_symm_apply,diagonal_apply]
  ext i j
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.of_apply,mul_smul_comm,mul_one,smul_mul_assoc,one_mul,← sub_smul,smul_smul]
  by_cases h : i = j
  · subst j
    simp
  · rw [← neg_sub (s i),neg_mul,mul_inv_cancel₀ (sub_ne_zero.mpr (hi.ne h)),
      neg_smul,one_smul,add_neg_cancel,Matrix.diagonal_apply_ne _ h]

theorem anchor_repr (H : B) (s : Fin d → ℝ)
    (he : p H = Matrix.diagonal (fun i => s i • (1 : A))) :
    H = diagonal p (fun i => s i • (1 : A)) := by
  refine p.injective (show p _ = p _ from ?_)
  rw [he,diagonal_apply]

theorem anchor_repr_bound (H : B) (s : Fin d → ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4)
    (he : p H = Matrix.diagonal (fun i => s i • (1 : A))) : ‖H‖ ≤ 4 := by
  rw [anchor_repr p H s he]
  refine (NonUnitalStarAlgHom.norm_apply_le (diagonal p) _).trans ?_
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  intro i
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (hs i).1]
  have h1 : ‖(1:A)‖ ≤ 1 := by
    nontriviality A
    exact (norm_one (α := A)).le
  exact (mul_le_of_le_one_right (hs i).1 h1).trans (hs i).2

end Skew

include hdec in
theorem skewAmplified_bound (hd : 0 < d) (s : Fin d → ℝ) (Z : B) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L) :
    ‖τ.toPreGNS (skewAmplified p s Z)‖ ≤ L * ‖τ.toPreGNS Z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [diag_energy θ τ p hdec,mul_pow,mul_left_comm (d:ℝ),diag_energy θ τ p hdec,
    skewAmplified,p.apply_symm_apply]
  simp only [Finset.mul_sum,Matrix.of_apply,← Complex.coe_smul,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  by_cases h : j = i
  · simpa [h] using hL
  · exact hg _ _ h

end SynchronousBinary.Tsirelson.Response.Blocks
