import SynchronousBinary.Tsirelson.ContrastBounds

/-! §12.3. Variation of the amplified bilinear form. This separates
variation of the finite coefficient matrix and of the diagonal gradient
terms. Only tracial two-norm bounds are needed on the two velocities. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

namespace Data
variable (D D' : Data) (cyc : ∀ a b, τ (a*b) = τ (b*a))
  {R R' U V : Fin 4 → B}

omit [StarOrderedRing B] [PartialOrder B] in
theorem norm_reflector {r : B} (hr : IsStarProjection r) :
    ‖1-r-r‖ ≤ 1 := by
  nontriviality B
  have he : 1-r-r = -reflect r := by unfold reflect; module
  have h := CStarRing.norm_star_mul_self (x := reflect r)
  rw [(reflect_adj hr).star_eq,reflect_sq hr,norm_one] at h
  rw [he,norm_neg]
  nlinarith

include cyc in
theorem mixed_pair_le (A X Y : B) :
    |(τ (A * (X * Y + Y * X))).re| ≤ 2 * ‖A‖ * two τ X * two τ Y := by
  have aux (x y : B) : |(τ (A * (x*y))).re| ≤ ‖A‖ * two τ x * two τ y := by
    rw [←mul_assoc]
    exact (trace_pair_bound τ cyc _ _).trans
      (mul_le_mul_of_nonneg_right (traceTwoNorm_mul_left τ _ _) (norm_nonneg _))
  rw [mul_add,map_add,Complex.add_re]
  exact (abs_add_le _ _).trans ((add_le_add (aux X Y) (aux Y X)).trans_eq (by ring))

include cyc in
theorem bilin_change {dc dg u v : ℝ}
    (hc : ∀ i j, |D.c i j - D'.c i j| ≤ dc)
    (hg : ∀ i, ‖D.grad R i * (1-R i-R i) - D'.grad R' i * (1-R' i-R' i)‖ ≤ dg)
    (hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hU : ∀ i, two τ (U i) ≤ u) (hV : ∀ i, two τ (V i) ≤ v) :
    |D.bilin τ R U V - D'.bilin τ R' U V| ≤ (16*dc + 8*dg) * u * v := by
  have hc' : 0 ≤ dc := (abs_nonneg _).trans (hc 0 0)
  have hg' : 0 ≤ dg := (norm_nonneg _).trans (hg 0)
  unfold bilin
  rw [add_sub_add_comm,add_sub_add_left_eq_sub]
  simp only [←Finset.sum_sub_distrib,←sub_mul,←Complex.sub_re,←map_sub]
  apply (abs_add_le _ _).trans
  refine (add_le_add ?_ ?_ : _ ≤ 4 * (4 * (dc * (u*v))) + 4 * (2*dg*u*v)).trans_eq (by ring)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have aux (i j : Fin 4) :
        |(D.c i j - D'.c i j) * (τ (U i * V j)).re| ≤ dc * (u*v) := by
      rw [abs_mul]
      exact mul_le_mul (hc i j) ((trace_pair_bound τ cyc _ _).trans
        (mul_le_mul (hU i) (hV j) (norm_nonneg _) hu)) (abs_nonneg _) hc'
    exact (Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => aux i j)))).trans_eq (by simp)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have aux (i : Fin 4) :=
      (mixed_pair_le τ cyc (_ : B) (U i) (V i)).trans
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hg i) (by norm_num : (0:ℝ) ≤ 2))
          (hU i) (norm_nonneg _) (by positivity)) (hV i) (norm_nonneg _) (by positivity))
    exact (Finset.sum_le_sum (fun i _ => aux i)).trans_eq (by simp)


omit [PartialOrder B] [StarOrderedRing B] in
theorem grad_zero_g (R : Fin 4 → B) (i : Fin 4) :
    D.grad R i - ({D with g := fun _ => 0} : Data).grad R i = cfc D.g (∑ j, R j) := by
  simp only [grad,residual,cfc_const_zero,add_zero,add_sub_cancel_left]

include cyc in
theorem bilin_zero_g (hr : Projections R) (U V : Fin 4 → B) :
    |D.bilin τ R U V - ({D with g := fun _ => 0} : Data).bilin τ R U V| ≤
      ∑ i, 2 * ‖cfc D.g (∑ j, R j)‖ * two τ (U i) * two τ (V i) := by
  unfold bilin
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Complex.sub_re,←map_sub,←sub_mul,←sub_mul,grad_zero_g]
  apply (mixed_pair_le τ cyc _ _ _).trans
  have h := (norm_mul_le (cfc D.g (∑ j, R j)) (1-R i-R i)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_reflector (hr i)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _)) (norm_nonneg _)

include cyc in
theorem bilin_zero_g_bound (hr : Projections R) {u v dg : ℝ}
    (hg : ‖cfc D.g (∑ j, R j)‖ ≤ dg)
    (hU : ∀ i, two τ (U i) ≤ u) (hV : ∀ i, two τ (V i) ≤ v) :
    |D.bilin τ R U V - ({D with g := fun _ => 0} : Data).bilin τ R U V| ≤
      8 * dg * u * v := by
  have hu := (norm_nonneg _).trans (hU 0)
  have hv := (norm_nonneg _).trans (hV 0)
  convert bilin_change τ D {D with g := fun _ => 0} cyc (R' := R) (dc := 0) (dg := dg)
    (fun i j => by simp) (fun i => by
      rw [←sub_mul,grad_zero_g]
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_reflector (hr i))).trans hg))
    hu hv hU hV using 1
  ring

omit [PartialOrder B] [StarOrderedRing B] in
theorem grad_change [Nontrivial B] (hr' : Projections R')
    (hc : ∀ i j, |D.c i j| ≤ 1)
    {dr db dc dg : ℝ} (hR : ∀ i, ‖R i - R' i‖ ≤ dr)
    (hB : ∀ i, |D.b i - D'.b i| ≤ db) (hC : ∀ i j, |D.c i j - D'.c i j| ≤ dc)
    (hG : ‖cfc D.g (∑ i, R i) - cfc D'.g (∑ i, R' i)‖ ≤ dg) (i : Fin 4) :
    ‖D.grad R i - D'.grad R' i‖ ≤ |D.z - D'.z| + db + 4*dc + 8*dr + dg := by
  have h₁ : ‖D.residual R - D'.residual R'‖ ≤ 4*dr + |D.z-D'.z| := by
    rw [residual,residual,sub_sub_sub_comm,←Finset.sum_sub_distrib,←sub_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs]
    exact add_le_add_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun j _ => hR j)).trans_eq (by simp))) _
  have h₂ : ‖D.b i • (1:B) - D'.b i • (1:B)‖ ≤ db := by
    rw [←sub_smul,norm_smul,norm_one,mul_one,Real.norm_eq_abs]
    exact hB i
  have h₃ (j : Fin 4) : ‖D.c i j • R j - D'.c i j • R' j‖ ≤ dr + dc := by
    rw [show D.c i j • R j - D'.c i j • R' j =
      D.c i j • (R j - R' j) + (D.c i j - D'.c i j) • R' j by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hc i j)).trans (hR j))
      ((mul_le_of_le_one_right (abs_nonneg _) ((hr' j).norm_le _)).trans (hC i j))
  have h₄ : ‖(∑ j, D.c i j • R j) - ∑ j, D'.c i j • R' j‖ ≤ 4*(dr+dc) := by
    rw [←Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => h₃ j)).trans_eq (by simp [mul_add]))
  have ha {X X' Y Y' : B} {x y : ℝ} (hx : ‖X-X'‖ ≤ x) (hy : ‖Y-Y'‖ ≤ y) :
      ‖(X+Y)-(X'+Y')‖ ≤ x+y := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  exact (ha (ha (ha h₁ h₂) h₄) hG).trans_eq (by ring)

omit [PartialOrder B] [StarOrderedRing B] in
theorem reflector_change (hr' : Projections R')
    (hg : ∀ i, ‖D.grad R i‖ ≤ 1)
    {dr dg : ℝ} (hR : ∀ i, ‖R i - R' i‖ ≤ dr)
    (hG : ∀ i, ‖D.grad R i - D'.grad R' i‖ ≤ dg) (i : Fin 4) :
    ‖D.grad R i * (1-R i-R i) - D'.grad R' i * (1-R' i-R' i)‖ ≤ dg + 2*dr := by
  have he : ‖(1-R i-R i) - (1-R' i-R' i)‖ ≤ 2*dr := by
    rw [show (1-R i-R i) - (1-R' i-R' i) = -((R i-R' i)+(R i-R' i)) by abel,
      norm_neg,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hR i) (hR i))
  rw [show D.grad R i * (1-R i-R i) - D'.grad R' i * (1-R' i-R' i) =
    (D.grad R i - D'.grad R' i) * (1-R' i-R' i) +
    D.grad R i * ((1-R i-R i) - (1-R' i-R' i)) by simp only [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_reflector (hr' i))).trans (hG i)))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans he)))

include cyc in
theorem bilin_change_bound [Nontrivial B] (hr' : Projections R')
    (hc : ∀ i j, |D.c i j| ≤ 1) (hg : ∀ i, ‖D.grad R i‖ ≤ 1)
    {δ u v : ℝ} (hz : |D.z-D'.z| ≤ δ)
    (hR : ∀ i, ‖R i - R' i‖ ≤ δ)
    (hB : ∀ i, |D.b i - D'.b i| ≤ δ) (hC : ∀ i j, |D.c i j - D'.c i j| ≤ δ)
    (hG : ‖cfc D.g (∑ i, R i) - cfc D'.g (∑ i, R' i)‖ ≤ δ)
    (hU : ∀ i, two τ (U i) ≤ u) (hV : ∀ i, two τ (V i) ≤ v) :
    |D.bilin τ R U V - D'.bilin τ R' U V| ≤ 152 * δ * u * v := by
  have h₁ (i : Fin 4) : ‖D.grad R i - D'.grad R' i‖ ≤ 15 * δ :=
    (D.grad_change D' hr' hc hR hB hC hG i).trans (by linarith only [hz])
  have h₂ := D.reflector_change D' hr' hg hR h₁
  exact (bilin_change τ D D' cyc hC h₂ ((norm_nonneg _).trans (hU 0))
    ((norm_nonneg _).trans (hV 0)) hU hV).trans_eq (by ring)

include cyc in
theorem bilin_change_total [Nontrivial B] (hr : Projections R) (hr' : Projections R')
    (hs : ∀ i j, D.c i j = D.c j i) (hc : ∀ i j, |D.c i j| ≤ 1)
    (hg : ∀ i, ‖D.grad R i‖ ≤ 1)
    {U' V' : Fin 4 → B} {δ u v du dv : ℝ} (hz : |D.z-D'.z| ≤ δ)
    (hR : ∀ i, ‖R i - R' i‖ ≤ δ) (hB : ∀ i, |D.b i - D'.b i| ≤ δ)
    (hC : ∀ i j, |D.c i j - D'.c i j| ≤ δ)
    (hG : ‖cfc D.g (∑ i, R i) - cfc D'.g (∑ i, R' i)‖ ≤ δ)
    (hU' : ∀ i, two τ (U' i) ≤ u) (hV : ∀ i, two τ (V i) ≤ v)
    (hV' : ∀ i, two τ (V' i) ≤ v)
    (hdU : ∀ i, two τ (U i - U' i) ≤ du) (hdV : ∀ i, two τ (V i - V' i) ≤ dv) :
    |D.bilin τ R U V - D'.bilin τ R' U' V'| ≤
      56 * du * v + 56 * dv * u + 152 * δ * u * v := by
  have h₁ := D.bilin_bound τ cyc hr hc hg (U := U-U') (V := V)
    ((norm_nonneg _).trans (hdU 0)) ((norm_nonneg _).trans (hV 0)) hdU hV
  have h₂ := D.bilin_bound τ cyc hr hc hg (U := V-V') (V := U')
    ((norm_nonneg _).trans (hdV 0)) ((norm_nonneg _).trans (hU' 0)) hdV hU'
  rw [bilin_sub] at h₁
  rw [bilin_sub,D.bilin_symm τ cyc hs R V U',D.bilin_symm τ cyc hs R V' U'] at h₂
  have h₃ := D.bilin_change_bound τ D' cyc hr' hc hg hz hR hB hC hG hU' hV'
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) h₃)

end Data
end SynchronousBinary.Tsirelson.GlobalCritical
