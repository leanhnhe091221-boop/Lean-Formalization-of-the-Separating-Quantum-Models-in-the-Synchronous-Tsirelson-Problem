import SynchronousBinary.Tsirelson.Split
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


/-! The pentagonal frame of §5.2.  The coordinates are algebraic, so no
choice of branches of the trigonometric functions is needed. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Cycle
open Matrix

def φ : ℝ := (1 + Real.sqrt 5) / 2
def z : ℝ := Real.sqrt (1 - φ^2/4)

theorem φ_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem φ_cube : φ ^ 3 = 2*φ + 1 := by
  linear_combination (φ+1) * φ_sq

theorem φ_four : φ ^ 4 = 3*φ + 2 := by
  linear_combination (φ^2+φ+2) * φ_sq

theorem φ_five : φ ^ 5 = 5*φ + 3 := by
  linear_combination (φ^3+φ^2+2*φ+3) * φ_sq

theorem φ_large : 3/2 < φ := by
  unfold φ
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem φ_small : φ < 2 := by
  unfold φ
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem z_pos : 0 < z := Real.sqrt_pos.2 (by linarith [φ_sq,φ_small])

theorem z_sq : z^2 = (3-φ)/4 := by
  rw [z,Real.sq_sqrt (by linarith [φ_sq,φ_small]),φ_sq]
  ring

def x : Fin 5 → ℝ := ![1, -φ/2, (φ-1)/2, (φ-1)/2, -φ/2]
def y : Fin 5 → ℝ := ![0, z, -φ*z, φ*z, -z]

def circ (a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a,b,c,c,b; b,a,b,c,c; c,b,a,b,c; c,c,b,a,b; b,c,c,b,a]

def M := circ φ 1 0

theorem M_apply (i j : Fin 5) : M i j =
    (if i = j then φ else 0) + (if j = i + 1 ∨ i = j + 1 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [M,circ] <;> decide

theorem lines : ThreeLines x y := by
  refine ⟨0,1,4,?_,?_,?_⟩
  · simpa [x,y] using z_pos.ne'
  · have hp : 0 < φ := by linarith [φ_large]
    change -φ/2 * (-z) - z * (-φ/2) ≠ 0
    nlinarith [mul_pos hp z_pos]
  · simpa [x,y] using z_pos.ne'

theorem unit (i : Fin 5) : x i ^ 2 + y i ^ 2 = 1 := by
  fin_cases i <;> norm_num [x,y,mul_pow,φ_sq,z_sq] <;> nlinarith [φ_sq]

/-- Three squares give an exact factorization of the shifted adjacency matrix. -/
theorem three_squares (a : Fin 5 → ℝ) :
    a ⬝ᵥ M *ᵥ a =
    φ * (a 0 + (φ-1)*(a 1+a 4))^2 + (a 1+a 2-(φ-1)*a 4)^2 +
    (φ-1) * (a 2 + φ*a 3 + a 4)^2 := by
  simp [M,circ,dotProduct,mulVec,Fin.sum_univ_succ]
  ring_nf
  simp only [φ_sq,φ_cube]
  ring

theorem M_psd : M.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M,circ]
  intro a
  have hp : 0 < φ := by linarith [φ_large]
  have hq : 0 < φ - 1 := by linarith [φ_large]
  rw [star_trivial, three_squares]
  positivity

theorem columns : M *ᵥ x = 0 ∧ M *ᵥ y = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [M,circ,x,y,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [φ_sq] <;> ring

theorem kernel (g : Fin 5 → ℝ) : M *ᵥ g = 0 ↔
    ∃ a b : ℝ, ∀ i, g i = (1 : Fin 5 → ℝ) i * (a * x i + b * y i) := by
  constructor
  · intro hg
    let b := (g 1 + g 0*φ/2) / z
    have hb : b*z = g 1 + g 0*φ/2 := div_mul_cancel₀ _ z_pos.ne'
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    norm_num [M,circ,mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2
    change φ*g 0 + (g 1 + g 4) = 0 at h0
    change 0*g 0 + (1*g 1 + (φ*g 2 + (1*g 3 + 0*g 4))) = 0 at h2
    refine ⟨g 0,b,?_⟩
    intro i
    fin_cases i <;> norm_num [x,y]
    · linarith
    · change g 2 = _
      linear_combination h1 + φ * hb + g 0 / 2 * φ_sq
    · change g 3 = _
      linear_combination h2 - φ * h1 - φ * hb + (g 1 - g 0/2) * φ_sq
    · change g 4 = _
      linarith
  · rintro ⟨a,b,hg⟩
    have he : g = a • x + b • y := by
      funext i
      simpa using hg i
    rw [he, mulVec_add,mulVec_smul,mulVec_smul,columns.1,columns.2,smul_zero,smul_zero,add_zero]

theorem frame : Frame M 1 x y :=
  ⟨M_psd,fun _ => by simp,unit,lines,kernel⟩

end SynchronousBinary.Tsirelson.Split.Cycle
