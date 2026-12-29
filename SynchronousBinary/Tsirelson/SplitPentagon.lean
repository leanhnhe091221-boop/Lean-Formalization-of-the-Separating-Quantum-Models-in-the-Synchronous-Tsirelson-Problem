import SynchronousBinary.Tsirelson.SplitCycle

/-! Computation of the doubled pentagonal matrix, §5.2. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Cycle
open Matrix

def F := circ ((12+φ)/5) ((7-4*φ)/5) ((6*φ-8)/5)

theorem F_explicit : F =
    circ ((25+Real.sqrt 5)/10) (1 - 2*Real.sqrt 5/5) (3*Real.sqrt 5/5 - 1) := by
  unfold F φ
  congr 1 <;> ring

def skew (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,a,b,-b,-a; -a,0,a,b,-b; -b,-a,0,a,b; b,-b,-a,0,a; a,b,-b,-a,0]

def K := skew (6*(φ-1)*z/5) (2*(φ-1)*z/5)

set_option maxHeartbeats 2400000 in
theorem D_circ : D M x y = circ φ (-φ/2) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D,M,circ,x,y] <;>
    ring_nf <;> simp only [z_sq] <;> ring_nf <;>
    simp only [φ_sq,φ_cube,φ_four] <;> ring

set_option maxHeartbeats 2400000 in
theorem R_circ : R M x y = skew z 0 := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hd : skew z 0 i i = 0 := by fin_cases i <;> rfl
    rw [hd,R,of_apply,mul_comm (y i),sub_self,mul_zero]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [R,M,circ,skew,x,y] <;>
    (try ring_nf) <;> (try simp only [φ_sq]) <;> linarith

set_option maxHeartbeats 3000000 in
theorem solve_K : regular M 1 x y * K = R M x y := by
  have hJ : vecMulVec (1 : Fin 5 → ℝ) (1 : Fin 5 → ℝ) = circ 1 1 1 := by
    ext i j
    rw [vecMulVec_apply,Pi.one_apply,Pi.one_apply,one_mul]
    fin_cases i <;> fin_cases j <;> rfl
  rw [regular,D_circ,R_circ,hJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K,circ,skew,mul_apply,Fin.sum_univ_succ] <;>
    (try ring_nf) <;> (try simp only [φ_sq]) <;> first | rfl | ring

theorem K_eq : (regular M 1 x y)⁻¹ * R M x y = K := by
  rw [← solve_K, nonsing_inv_mul_cancel_left _
    _ ((isUnit_iff_isUnit_det _).mp frame.regular_pd.isUnit)]

set_option maxHeartbeats 3000000 in
theorem H_circ : M + H M 1 x y = F := by
  rw [H, Matrix.mul_assoc, K_eq,D_circ,R_circ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K,M,F,circ,skew,mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [z_sq] <;> (try ring_nf) <;> (try simp only [φ_sq]) <;> first | rfl | ring

theorem S_circ : S M 1 x y =
    fromBlocks F (M+M-F) (M+M-F) F := by
  have hsub : M - H M 1 x y = M + M - F := by rw [← H_circ]; abel
  rw [S,doubled,H_circ,hsub]

end SynchronousBinary.Tsirelson.Split.Cycle
