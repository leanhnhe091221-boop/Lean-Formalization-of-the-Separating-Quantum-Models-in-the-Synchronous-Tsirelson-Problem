import SynchronousBinary.Six.Geometry.SixWallColumns

/-! The constant Dirichlet pencil over an arbitrary coefficient algebra is
the unital scalar amplification of the scalar pencil. Consequently its
folded inverse has exactly the scalar finite Green entries, not an
asymptotic replacement of the finite model. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix MatrixAnalysis LogTrace Walls WallRemoval
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Ring Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def scalarAmp (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (m : ℕ) : CMatrix m →⋆ₐ[ℂ] Block (Fin m) A :=
  (CStarMatrix.ofMatrixStarAlgEquiv : Matrix (Fin m) (Fin m) A ≃⋆ₐ[ℂ] Block (Fin m) A).toStarAlgHom.comp
  { (Algebra.ofId ℂ A).mapMatrix with
    map_star' := by intro M; apply Matrix.ext; intro i j; change algebraMap ℂ A (star (M j i))=star (algebraMap ℂ A (M j i)); simp only [Algebra.algebraMap_eq_smul_one,star_smul,star_one] }

def free (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (m : ℕ) (θ : ℝ) := scalarAmp A m (hamiltonian m θ)

private lemma gram_up (m : ℕ) : star (up m)*up m=Matrix.diagonal (fun j : Fin m=>if j.val=0 then (0:ℂ) else 1) := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,up,apply_ite star,star_one,star_zero]
  by_cases e : i=j
  · subst j; rw [Matrix.diagonal_apply_eq]; by_cases z : i.val=0
    · rw [if_pos z]; exact sum_eq_zero (fun k _=>by rw [if_neg (by omega : k.val+1≠i.val),zero_mul])
    · let k : Fin m := ⟨i.val-1,by omega⟩; have pr : k.val+1=i.val := by dsimp [k]; omega
      rw [if_neg z,sum_eq_single k,if_pos pr,one_mul]
      · intro s _ ne; rw [if_neg (fun h=>ne (Fin.ext (by omega))),zero_mul]
      · simp
  · rw [Matrix.diagonal_apply_ne _ e]; apply sum_eq_zero; intro k _; by_cases z : k.val+1=i.val
    · rw [if_pos z,if_neg (fun t=>e (Fin.ext (z.symm.trans t))),mul_zero]
    · rw [if_neg z,zero_mul]

lemma up_norm_le (m : ℕ) [NeZero m] : ‖up m‖≤1 := by
  have d : ‖star (up m)*up m‖≤1 := by rw [gram_up,Matrix.l2_opNorm_diagonal]; apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i; split_ifs <;> simp
  rw [CStarRing.norm_star_mul_self] at d; have u : ‖up m‖≤1 := by nlinarith only [d,norm_nonneg (up m)]
  exact u

lemma norm_free (m : ℕ) [NeZero m] (θ : ℝ) : ‖free A m θ‖≤4 := by
  have u := up_norm_le m
  have two : ‖((2*Real.cos θ:ℝ):ℂ) • (1:CMatrix m)‖≤2 := by rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]; linarith only [Real.abs_cos_le_one θ]
  refine (NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le (scalarAmp A m) _)).trans ?_; rw [hamiltonian]
  exact (norm_sub_le ..).trans (by linarith only [norm_add_le (up m) (star (up m)),norm_star (up m),u,two])

lemma scalar_inverse (m : ℕ) [NeZero m] (θ : ℝ) {y : ℝ} (hy : 0<y) : (shift (free A m θ) y)⁻¹ʳ=scalarAmp A m (inverse m θ y) := by
  let φ := scalarAmp A m; let X := pencil m θ y
  have u : IsUnit X := shift_unit (free_sa _ _) hy
  have e : φ X=shift (free A m θ) y := by change φ (((y:ℂ)*Complex.I) • 1-hamiltonian m θ)=_; rw [map_sub,map_smul,map_one]; rfl
  rw [←e]; apply (u.map φ).mul_left_inj.mp; rw [Ring.inverse_mul_cancel _ (u.map φ),←map_mul,show inverse m θ y*X=1 from Ring.inverse_mul_cancel _ u,map_one]

variable {m : ℕ} [NeZero m] {K : Type} [Fintype K] [DecidableEq K] {I : K→Type} [∀ k,Fintype (I k)]
lemma actual_rows (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→Fin m) (iso : (columns F atSite)ᴴ*columns F atSite=1) (θ : ℝ) {y : ℝ} (hy : 0<y) :
    (rectFold (columns F atSite) iso).project (shift (free A m θ) y)⁻¹ʳ=block (rowProduct (inverse m θ y) F atSite) := by
  rw [scalar_inverse m θ hy]; change block ((columns F atSite)ᴴ*((inverse m θ y).map (algebraMap ℂ A))*columns F atSite)=_; rw [folded_entries]

end SynchronousBinary.Six.Path.BlockTrace
