import SynchronousBinary.Tsirelson.SplitPentagon

/-! The ordered minor, diagonal correction and Schur complement used
to obtain (5.1). All coefficients are exact. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Cycle
open Matrix

def terminals : Fin 5 → Fin 5 ⊕ Fin 5 :=
  ![Sum.inl 0, Sum.inr 1, Sum.inr 4, Sum.inr 3, Sum.inr 2]
def internal : Fin 3 → Fin 5 ⊕ Fin 5 :=
  ![Sum.inl 1, Sum.inl 4, Sum.inr 0]

def w := (6*φ-3)/5
def a := (3+4*φ)/5
def B : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4+w, w-1, a; w-1, 4+w, a; a, a, w]

theorem w_explicit : w = 3*Real.sqrt 5 / 5 := by unfold w φ; ring

private def f₀ := (12+φ)/5
private def f₁ := (7-4*φ)/5
private def f₂ := (6*φ-8)/5
private def j₀ := φ+φ-f₀
private def j₁ := 1+1-f₁
private def j₂ := 0+0-f₂

def TT : Matrix (Fin 5) (Fin 5) ℝ :=
  !![f₀,j₁,j₁,j₂,j₂; j₁,f₀,f₂,f₂,f₁; j₁,f₂,f₀,f₁,f₂;
     j₂,f₂,f₁,f₀,f₁; j₂,f₁,f₂,f₁,f₀]

def CT : Matrix (Fin 3) (Fin 5) ℝ :=
  !![f₁,j₀,j₂,j₂,j₁; f₁,j₂,j₀,j₁,j₂; j₀,f₁,f₁,f₂,f₂]

theorem TT_eq : (S M 1 x y).submatrix terminals terminals = TT := by
  rw [S_circ]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem CT_eq : (S M 1 x y).submatrix internal terminals = CT := by
  rw [S_circ]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem TC_eq : (S M 1 x y).submatrix terminals internal = CTᵀ := by
  rw [S_circ]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem correction : B =
    (S M 1 x y).submatrix internal internal +
      diagonal ![4+w-(12+φ)/5,4+w-(12+φ)/5,w-(12+φ)/5] := by
  have h : (S M 1 x y).submatrix internal internal =
      !![f₀,f₂,j₁; f₂,f₀,j₁; j₁,j₁,f₀] := by
    rw [S_circ]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B,w,a,j₁,f₀,f₁,f₂,diagonal_apply] <;> ring

theorem B_squares (v : Fin 3 → ℝ) :
    v ⬝ᵥ B *ᵥ v = 5/2 * (v 0-v 1)^2 +
      (3*a/2) * (v 0+v 1+2*v 2/3)^2 + ((2*φ-3)/3) * (v 2)^2 := by
  simp [B,w,a,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem B_pd : B.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  intro v hv
  rw [star_trivial,B_squares]
  have ha : 0 < 3*a/2 := by unfold a; linarith [φ_large]
  have hp : 0 < (2*φ-3)/3 := by linarith [φ_large]
  have h₀ := mul_nonneg (by norm_num : (0:ℝ) ≤ 5/2) (sq_nonneg (v 0 - v 1))
  have h₁ := mul_nonneg ha.le (sq_nonneg (v 0+v 1+2*v 2/3))
  have h₂ := mul_nonneg hp.le (sq_nonneg (v 2))
  refine lt_of_le_of_ne (add_nonneg (add_nonneg h₀ h₁) h₂) ?_
  intro he
  obtain ⟨hs,hz⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg h₀ h₁) h₂).1 he.symm
  obtain ⟨hu,hv'⟩ := (add_eq_zero_iff_of_nonneg h₀ h₁).1 hs
  have hu' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left (by norm_num))
  have hv'' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv').resolve_left ha.ne')
  have hz' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')
  apply hv
  funext i
  rw [Pi.zero_apply]
  fin_cases i
  · change v 0 = 0
    linarith
  · change v 1 = 0
    linarith
  · exact hz'

def Binv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![8/5, 7/5, -φ^3; 7/5, 8/5, -φ^3; -φ^3, -φ^3, 3*φ^3]

set_option maxHeartbeats 1000000 in
theorem B_inv : B⁻¹ = Binv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B,Binv,a,w,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_succ,φ_cube] <;>
    ring_nf <;> simp only [φ_sq] <;> ring

def schur : Matrix (Fin 5) (Fin 5) ℝ :=
  (S M 1 x y).submatrix terminals terminals -
  (S M 1 x y).submatrix terminals internal * B⁻¹ * (S M 1 x y).submatrix internal terminals

def L : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2*φ-3, φ, φ, φ-1, φ-1;
      φ, φ+1, 2-φ, φ-1, 0;
      φ, 2-φ, φ+1, 0, φ-1;
      φ-1, φ-1, 0, φ, 0;
      φ-1, 0, φ-1, 0, φ]

set_option maxHeartbeats 12000000 in
theorem schur_explicit : schur = L := by
  rw [schur,TT_eq,TC_eq,CT_eq,B_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L,TT,CT,j₀,j₁,j₂,f₀,f₁,f₂,Binv,mul_apply,Fin.sum_univ_succ,φ_cube] <;>
    ring_nf <;> simp only [φ_sq,φ_cube] <;> ring

theorem φ_inv : φ⁻¹ = φ-1 := by
  apply inv_eq_of_mul_eq_one_right
  linarith [φ_sq]

theorem φ_inv_cube : (φ⁻¹)^3 = 2*φ-3 := by
  rw [φ_inv]
  linear_combination (φ-2) * φ_sq

set_option maxHeartbeats 1500000 in
/-- The congruence after Schur elimination. The last three terms depend
only on the individual second moments. -/
theorem score_identity (t g X Y u v : ℝ) :
    let r : Fin 5 → ℝ := ![t*g, X, -Y, -(φ^2)*u, φ^2*v]
    (r ⬝ᵥ schur *ᵥ r)/φ =
      (u-X-t*g)^2 + (v-Y+t*g)^2 - 2*(φ⁻¹)^3*X*Y +
      (3-3*φ)*t^2*g^2 + (φ-1)*(X^2+Y^2) + (3*φ+1)*(u^2+v^2) := by
  dsimp only
  rw [schur_explicit,φ_inv_cube,div_eq_iff (by linarith [φ_large] : φ ≠ 0)]
  simp [L,dotProduct,mulVec,Fin.sum_univ_succ]
  ring_nf
  simp only [φ_sq,φ_cube,φ_five]
  ring

end SynchronousBinary.Tsirelson.Split.Cycle
