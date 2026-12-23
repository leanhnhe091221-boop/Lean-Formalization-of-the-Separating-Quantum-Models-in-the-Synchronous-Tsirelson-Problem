import SynchronousBinary.Six.Pencils.SixPencilBlocks

/-! One bound for the coefficient arrays of the actual sixth pencil. It depends
only on the fixed paper parameters, not on the number of sites, trace, or target
algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A]

structure CoeffBounds (C : Coefficients A) (m : ℝ) : Prop where
  nonneg : 0≤m
  diag : ‖C.M+C.U‖+‖C.N+C.V‖ ≤ m
  off : ‖C.L‖+‖C.Z‖ ≤ m

def frameBound (d v u κ a b : ℝ) := (|v| * d⁻¹+|u*d| * d⁻¹+v^2 + |v+u*d| * d⁻¹) +
  (|a|+|b|+|2*v*κ|+|κ| * d⁻¹ + (|a|+|κ| * d⁻¹)) + (|v| *5+(|u| *5+|κ| *5))

private theorem nsmul_le (u : ℝ) {X : A} {b : ℝ} (hx : ‖X‖ ≤ b) : ‖u • X‖ ≤ |u| *b := by rw [norm_smul,Real.norm_eq_abs]; gcongr
private theorem nsmul_le_one (u : ℝ) {X : A} (hx : ‖X‖ ≤ 1) : ‖u • X‖ ≤ |u| := by simpa only [mul_one] using nsmul_le u hx
theorem sandwich (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (x : A) : ‖p*x*q‖ ≤ ‖x‖ := by
  have h := mul_le_mul_of_nonneg_right (norm_mul_le p x) (norm_nonneg q)
  calc _ ≤ (‖p‖*‖x‖)*‖q‖ := (norm_mul_le ..).trans h
       _ ≤ (1*‖x‖)*1 := mul_le_mul (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ hp) (norm_nonneg _)) (IsStarProjection.norm_le _ hq) (norm_nonneg _) (by positivity)
       _ = _ := by ring

lemma companion_bound (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) {δ : ℝ} (d0 : 0≤δ) (d1 : δ≤1) : ‖companion p q δ‖ ≤ 5 := by
  nontriviality A
  have p1 := IsStarProjection.norm_le _ hp; have q1 := IsStarProjection.norm_le _ hq
  have n : ‖p+q-1‖ ≤ 3 := (norm_sub_le ..).trans (by rw [norm_one]; linarith only [norm_add_le p q,p1,q1])
  have m : ‖p-q‖ ≤ 2 := (norm_sub_le ..).trans (by linarith only [p1,q1])
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg d0]; linarith only [n,mul_le_mul d1 m (norm_nonneg _) zero_le_one]

lemma CoeffBounds.at_scale {C : Coefficients A} {m s : ℝ} (h : CoeffBounds C m) (s0 : 0≤s) (s1 : s≤1) :
    ‖C.diagonalAt s‖ ≤ m*s^2 ∧ ‖C.offAt s‖ ≤ m*s := by
  have sq : s^2 ≤ s := by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
  have cube : s^3 ≤ s^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) s1
  constructor
  · apply (norm_add_le ..).trans; rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg s0 3)]
    linarith only [mul_le_mul_of_nonneg_right h.diag (sq_nonneg s),mul_le_mul_of_nonneg_right cube (norm_nonneg (C.N+C.V))]
  · apply (norm_add_le ..).trans; rw [norm_smul,norm_smul,Real.norm_of_nonneg s0,Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_right h.off s0,mul_le_mul_of_nonneg_right sq (norm_nonneg C.Z)]

theorem coefficients_bound [PartialOrder A] [StarOrderedRing A] {E F D X Y W₀ W₁ : A} (he : IsStarProjection E) (hf : IsStarProjection F)
    {d : ℝ} (d0 : 0<d) (d1 : d≤1) (D0 : Rect E E D) (X0 : Rect E E X) (Y0 : Rect F F Y)
    (Dp : 0≤D) (Xp : 0≤X) (Yp : 0≤Y) (Dl : d • E≤D) (Xl : d • E≤X) (Yl : d • F≤Y) (Du : D≤E) (Xu : X≤E)
    (w0 : ‖W₀‖ ≤ 5) (w1 : ‖W₁‖ ≤ 5) (v u κ a b : ℝ) :
    CoeffBounds (coefficients E F D X Y W₀ W₁ d v u κ a b) (frameBound d v u κ a b) := by
  let di := cornerInverse E D; let xi := cornerInverse E X; let yi := cornerInverse F Y
  have dB := (cornerInverse_spec _ _ he Dp.isSelfAdjoint D0.left d0 d1 Dl).bound
  have xB := (cornerInverse_spec _ _ he Xp.isSelfAdjoint X0.left d0 d1 Xl).bound
  have yB := (cornerInverse_spec _ _ hf Yp.isSelfAdjoint Y0.left d0 d1 Yl).bound
  have nD := (CStarAlgebra.norm_le_one_iff_of_nonneg D Dp).mpr (Du.trans he.le_one)
  have nX := (CStarAlgebra.norm_le_one_iff_of_nonneg X Xp).mpr (Xu.trans he.le_one)
  let C := coefficients E F D X Y W₀ W₁ d v u κ a b
  have m : ‖C.M‖ ≤ |v| *d⁻¹+|u*d| *d⁻¹+v^2 := by
    apply (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans _)
    exact add_le_add (add_le_add (nsmul_le v xB) (nsmul_le _ dB)) ((nsmul_le_one (v^2) nX).trans_eq (abs_of_nonneg (sq_nonneg v)))
  have n : ‖C.N‖ ≤ |a|+|b|+|2*v*κ|+|κ| *d⁻¹ := by
    apply (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ((add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans _))
    exact add_le_add (add_le_add (add_le_add (nsmul_le_one _ (IsStarProjection.norm_le _ he)) (nsmul_le_one _ nD)) (nsmul_le_one _ nX)) (nsmul_le _ xB)
  have u' : ‖C.U‖ ≤ |v+u*d| *d⁻¹ := by simpa only [C,coefficients,abs_neg] using nsmul_le (-(v+u*d)) yB
  have v' : ‖C.V‖ ≤ |a|+|κ| *d⁻¹ := (norm_sub_le ..).trans (add_le_add (nsmul_le_one _ (IsStarProjection.norm_le _ hf)) (nsmul_le _ yB))
  have z : ‖C.Z‖ ≤ |u| *5+|κ| *5 := (norm_add_le ..).trans (add_le_add (nsmul_le u w0) (nsmul_le κ w1))
  have l : ‖C.L‖ ≤ |v| *5 := nsmul_le v w1
  have dpos := inv_pos.mpr d0
  refine ⟨by unfold frameBound; positivity,?_,?_⟩
  · apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans; change ‖C.M‖+‖C.U‖+(‖C.N‖+‖C.V‖) ≤ _
    unfold frameBound; linarith only [m,n,u',v',l,z,norm_nonneg C.L,norm_nonneg C.Z]
  · change ‖C.L‖+‖C.Z‖ ≤ _; unfold frameBound
    linarith only [m,n,u',v',l,z,norm_nonneg C.M,norm_nonneg C.U,norm_nonneg C.N,norm_nonneg C.V]

end SynchronousBinary.Six.Front
