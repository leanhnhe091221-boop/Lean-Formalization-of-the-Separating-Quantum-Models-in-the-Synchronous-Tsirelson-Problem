import SynchronousBinary.Tsirelson.HornBlockDef
import SynchronousBinary.Tsirelson.HornKernelDef

/-! Matrix amplification of a tracial state, and regular permutation labels. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Block
open Matrix SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {B I G : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I]

abbrev rep : Matrix I I B ≃⋆ₐ[ℂ] CStarMatrix I I B :=
  CStarMatrix.ofMatrixStarAlgEquiv

omit [PartialOrder B] [StarOrderedRing B] [DecidableEq I] in
theorem rep_real (a : ℝ) (X : Matrix I I B) : rep (a • X) = a • rep X := rfl

def amp (τ : B →ₚ[ℂ] ℂ) : CStarMatrix I I B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((Fintype.card I : ℂ)⁻¹ • (representedTrace rep τ).toLinearMap)
    (by
      intro a ha
      change 0 ≤ (Fintype.card I : ℂ)⁻¹ * representedTrace rep τ a
      exact mul_nonneg (by positivity) ((representedTrace _ _).map_nonneg ha))

variable (τ : B →ₚ[ℂ] ℂ)

theorem amp_one [Nonempty I] (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x)) :
    amp (I := I) τ 1 = 1 := by
  change (Fintype.card I : ℂ)⁻¹ * representedTrace (rep (I := I)) τ 1 = _
  rw [(representedTrace_properties _ _ hτ ht).1,inv_mul_cancel₀ (by positivity)]

theorem amp_tr (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (x y : CStarMatrix I I B) : amp τ (x*y) = amp τ (y*x) := by
  change (Fintype.card I : ℂ)⁻¹ * representedTrace rep τ (x*y) =
    (Fintype.card I : ℂ)⁻¹ * representedTrace rep τ (y*x)
  rw [(representedTrace_properties _ _ hτ ht).2]

theorem amp_rep (X : Matrix I I B) :
    amp τ (rep X) = (∑ i, τ (X i i)) / Fintype.card I := by
  change (Fintype.card I : ℂ)⁻¹ * representedTrace rep τ (rep X) = _
  rw [representedTrace_map,div_eq_inv_mul]

theorem amp_re (X : Matrix I I B) :
    (amp τ (rep X)).re = (∑ i, (τ (X i i)).re) / Fintype.card I := by
  rw [amp_rep,Complex.div_natCast_re,Complex.re_sum]

theorem norm_sq_trace (x : B) : ‖τ.toPreGNS x‖ ^ 2 = (τ (star x * x)).re := by
  have h := congrArg Complex.re (τ.preGNS_norm_sq (τ.toPreGNS x))
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, PositiveLinearMap.ofPreGNS_toPreGNS] using h

theorem diag_square (d : I → B) :
    ‖(amp τ).toPreGNS (rep (diagonal d))‖ ^ 2 =
      (∑ i, ‖τ.toPreGNS (d i)‖ ^ 2) / Fintype.card I := by
  rw [norm_sq_trace,← map_star, ← map_mul, amp_re]
  simp [star_eq_conjTranspose, norm_sq_trace]

omit [PartialOrder B] [StarOrderedRing B] [Fintype I] in
theorem star_diag (d : I → B) : star (diagonal d) = diagonal (fun i => star (d i)) := by
  simp [star_eq_conjTranspose]

theorem diag_mono {d e : I → B} (h : ∀ i, d i ≤ e i) :
    rep (diagonal d) ≤ rep (diagonal e) := by
  rw [← sub_nonneg,← map_sub,diagonal_sub]
  let W : Matrix I I B := diagonal fun i => CFC.sqrt (e i - d i)
  have hx : star W * W = diagonal (fun i => e i - d i) := by
    unfold W
    rw [star_diag,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (h i))])
  rw [← hx,map_mul,map_star]
  exact star_mul_self_nonneg _

variable [Group G] [DecidableEq G] [Fintype G]

/-- Tensor with the left regular representation of the label. -/
def label (g : G) (A : Matrix I I B) : Matrix (I × G) (I × G) B :=
  Matrix.of fun i j => if i.2 = g * j.2 then A i.1 j.1 else 0

omit [PartialOrder B] [StarOrderedRing B] [DecidableEq I] in
theorem label_mul (g h : G) (A C : Matrix I I B) :
    label g A * label h C = label (g*h) (A*C) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [mul_apply,Fintype.sum_prod_type]
  simp [label,mul_apply, mul_ite, mul_assoc,Finset.sum_ite_irrel]

omit [PartialOrder B] [StarOrderedRing B] [Fintype I] [DecidableEq I] [Fintype G] in
theorem label_star (g : G) (A : Matrix I I B) :
    star (label g A) = label g⁻¹ (star A) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [label,eq_inv_mul_iff_mul_eq,eq_comm,apply_ite (star : B → B)]

omit [PartialOrder B] [StarOrderedRing B] [Fintype I] [DecidableEq I] [Fintype G] in
theorem label_smul (g : G) (A : Matrix I I B) (t : ℝ) :
    label g (t • A) = t • label g A := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [label, smul_ite]

omit [PartialOrder B] [StarOrderedRing B] [Fintype I] [Fintype G] in
theorem label_diag (d : I → B) :
    label (1:G) (diagonal d) = diagonal (fun i => d i.1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · subst b
    simp [label,diagonal_apply]
  · simp [label,h,diagonal_apply]

omit [PartialOrder B] [StarOrderedRing B] [Fintype I] [Fintype G] in
theorem label_one : label (1:G) (1 : Matrix I I B) = 1 := by
  simpa only [diagonal_one] using label_diag (G := G) (fun _ : I => (1:B))

omit [PartialOrder B] [StarOrderedRing B] in
theorem label_prod {J : Type} (u : J → G) (Y : J → Matrix I I B) (w : List J) :
    (w.map fun i => label (u i) (Y i)).prod =
      label (w.map u).prod (w.map Y).prod := by
  induction w with
  | nil => simp [label_one]
  | cons i w ih => simp only [List.map_cons, List.prod_cons, ih,label_mul]

theorem label_ortho {J : Type} (u : J → G) (Y : J → Matrix I I B) (v w : List J)
    (h : (v.map u).prod ≠ (w.map u).prod) :
    let X := fun i => rep (label (u i) (Y i))
    amp τ (star (v.map X).prod * (w.map X).prod) = 0 := by
  intro X
  have eq (z : List J) : (z.map X).prod = rep (label (z.map u).prod (z.map Y).prod) := by
    rw [← label_prod, map_list_prod,List.map_map]
    rfl
  rw [eq,eq, ← map_star, ← map_mul, label_star, label_mul, amp_rep]
  have hn {a b c : G} (hab : a ≠ b) : c ≠ a⁻¹ * b * c := by
    intro he
    have ha := mul_right_cancel (show 1 * c = a⁻¹ * b * c from (one_mul _).trans he)
    exact hab ((inv_mul_eq_one.mp ha.symm))
  rw [Finset.sum_eq_zero (fun j _ => by simp only [label,of_apply,if_neg (hn h),map_zero]),zero_div]

end SynchronousBinary.Tsirelson.Weighted.Horn.Block
