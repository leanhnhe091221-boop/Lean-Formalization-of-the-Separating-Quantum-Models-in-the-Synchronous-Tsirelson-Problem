import SynchronousBinary.Six.Analysis.SixScaledResolvent
import Mathlib.Analysis.Normed.Group.Tannery

/-! A dominated-convergence bound that is uniform even when the finite
tracial algebra and the two PVMs change at every index. The majorant is
summable in the number of round trips *after* integration on the half-line. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Filter Real MeasureTheory Set
open scoped Topology ComplexOrder CStarAlgebra

/-- All spatial entries at one scale; the algebras of the two diagonal
fields need not commute. -/
structure Kernel (I J : Type) where
  left : ℝ→I→ℂ
  right : ℝ→J→ℂ
  weight : ℝ→ℝ
  left_cont : ∀ i,Continuous (fun s=>left s i)
  right_cont : ∀ j,Continuous (fun s=>right s j)
  weight_cont : Continuous weight

namespace Kernel
variable {I J : Type} [Fintype I] [Fintype J]
structure Model (I J : Type) [Fintype I] [Fintype J] where
  A : Type
  [cstar : CStarAlgebra A]
  [nontrivial : Nontrivial A]
  trace : A →ₗ[ℝ] ℝ
  cont : Continuous trace
  norm_trace : ∀ x,|trace x|≤‖x‖
  F : Resolution I A
  E : Resolution J A
attribute [instance] Model.cstar Model.nontrivial

variable (k : Kernel I J) (M : Model I J)
def round (s : ℝ) := diagonalField M.F (k.left s)*diagonalField M.E (k.right s)
def mode (n : ℕ) (s : ℝ) := k.weight s*term M.trace (k.round M) n s
def series := -(∑' n : ℕ,∫ s in Ioi 0,k.mode M n s)

def Controlled (η C : ℝ) : Prop := ∀ s,0≤s → (∀ i,‖k.left s i‖≤exp (-η*s)) ∧ (∀ j,‖k.right s j‖≤exp (-η*s)) ∧ |k.weight s|≤C*exp (η*s)

lemma round_cont : Continuous (k.round M) := by
  have l : Continuous (fun v : I→ℂ=>diagonalField M.F v) := map_continuous _
  have r : Continuous (fun v : J→ℂ=>diagonalField M.E v) := map_continuous _
  exact (l.comp (continuous_pi k.left_cont)).mul (r.comp (continuous_pi k.right_cont))
lemma mode_cont (n : ℕ) : Continuous (k.mode M n) := k.weight_cont.mul ((M.cont.comp ((k.round_cont M).pow (n+1))).div_const _)

private lemma diag_bound {A : Type} [CStarAlgebra A] {V : Type} [Fintype V] (F : Resolution V A) (v : V→ℂ) {c : ℝ} (c0 : 0≤c) (h : ∀ i,‖v i‖≤c) : ‖diagonalField F v‖≤c :=
  (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg c0).mpr h)
private lemma pow_dist {A : Type} [CStarAlgebra A] [Nontrivial A] {U V : A} (u : ‖U‖≤1) (v : ‖V‖≤1) (n : ℕ) : ‖U^n-V^n‖≤n*‖U-V‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show U^n*U-V^n*V=(U^n-V^n)*U+V^n*(U-V) by noncomm_ring]
    have hp := (norm_pow_le V n).trans (pow_le_one₀ (norm_nonneg _) v)
    calc _ ≤ ‖U^n-V^n‖*‖U‖+‖V^n‖*‖U-V‖ := (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
         _ ≤ (n:ℝ)*‖U-V‖*1+1*‖U-V‖ := add_le_add (mul_le_mul ih u (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
         _ = _ := by push_cast; ring

lemma major_bound {η C : ℝ} (e0 : 0<η) (ctrl : k.Controlled η C) (n : ℕ) {s : ℝ} (s0 : 0≤s) :
    |k.mode M n s|≤C*exp ((-η*((n:ℝ)+1))*s)/((n:ℝ)+1) := by
  obtain ⟨L,R,W⟩ := ctrl s s0; let r := exp (-η*s); have r0 : 0≤r := (Real.exp_pos _).le
  have μ : ‖k.round M s‖≤r*r := (norm_mul_le ..).trans (mul_le_mul (diag_bound M.F _ r0 L) (diag_bound M.E _ r0 R) (norm_nonneg _) r0)
  have c0 : 0≤C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans W) (Real.exp_pos _)
  have m := (M.norm_trace _).trans ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) μ (n+1)))
  rw [mode,term,abs_mul,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1),←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  refine (mul_le_mul W m (abs_nonneg _) (mul_nonneg c0 (Real.exp_pos _).le)).trans ?_
  dsimp only [r]; rw [←Real.exp_add,←Real.exp_nat_mul, mul_assoc,←Real.exp_add]; apply mul_le_mul_of_nonneg_left _ c0; apply Real.exp_le_exp.mpr; push_cast
  nlinarith only [mul_nonneg (mul_nonneg e0.le s0) (Nat.cast_nonneg (α:=ℝ) n)]

private lemma round_diff (q : Kernel I J) (s : ℝ) (R : ∀ j,‖k.right s j‖≤1)
    (P : ∀ i,‖q.left s i‖≤1) :
    ‖k.round M s-q.round M s‖≤‖k.left s-q.left s‖+‖k.right s-q.right s‖ := by
  let x := diagonalField M.F (k.left s); let y := diagonalField M.E (k.right s)
  let x' := diagonalField M.F (q.left s); let y' := diagonalField M.E (q.right s)
  change ‖x*y-x'*y'‖≤_; rw [show x*y-x'*y'=(x-x')*y+x'*(y-y') by noncomm_ring]
  have ax : ‖x-x'‖≤‖k.left s-q.left s‖ := by dsimp [x,x']; rw [←map_sub]; exact diagonal_contraction _ _
  have ay : ‖y-y'‖≤‖k.right s-q.right s‖ := by dsimp [y,y']; rw [←map_sub]; exact diagonal_contraction _ _
  exact (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (diag_bound M.E _ zero_le_one R)).trans ax) ((mul_le_of_le_one_left (norm_nonneg _) (diag_bound M.F _ zero_le_one P)).trans ay)))

lemma local_diff (q : Kernel I J) {η C : ℝ} (e0 : 0<η) (ck : k.Controlled η C) (cq : q.Controlled η C) (n : ℕ) {s : ℝ} (s0 : 0≤s) :
    |k.mode M n s-q.mode M n s|≤|k.weight s-q.weight s|/((n:ℝ)+1)+|q.weight s| *(‖k.left s-q.left s‖+‖k.right s-q.right s‖) := by
  have eq (v : Kernel I J) (c : v.Controlled η C) : (∀ i,‖v.left s i‖≤1) ∧ (∀ j,‖v.right s j‖≤1) ∧ ‖v.round M s‖≤1 := by
    have h := c s s0; have r1 : exp (-η*s)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e0.le) s0)
    have L (i) := (h.1 i).trans r1; have R (j) := (h.2.1 j).trans r1
    exact ⟨L,R,(norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (diag_bound M.E _ zero_le_one R)).trans (diag_bound M.F _ zero_le_one L))⟩
  obtain ⟨_,R,u⟩ := eq k ck; obtain ⟨P,_,v⟩ := eq q cq
  let z := k.round M s; let t := q.round M s; let d : ℝ := n+1
  have dp : 0<d := by dsimp [d]; positivity
  have one : |M.trace (z^(n+1))|≤1 := (M.norm_trace _).trans ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg z) u))
  have diff : |M.trace (z^(n+1))-M.trace (t^(n+1))|≤d*(‖k.left s-q.left s‖+‖k.right s-q.right s‖) := by
    rw [←map_sub]; exact (M.norm_trace _).trans ((pow_dist u v _).trans (by push_cast; exact mul_le_mul_of_nonneg_left (round_diff k M q s R P) dp.le))
  let U := M.trace (z^(n+1)); let V := M.trace (t^(n+1))
  change |k.weight s*(U/d)-q.weight s*(V/d)|≤_/d+_*(‖_‖+‖_‖)
  rw [show k.weight s*(U/d)-q.weight s*(V/d)=(k.weight s-q.weight s)*(U/d)+q.weight s*((U-V)/d) by ring]
  refine (abs_add_le ..).trans ?_; simp only [abs_mul,abs_div,abs_of_pos dp]; apply add_le_add
  · rw [←mul_div_assoc,div_le_div_iff_of_pos_right dp]; exact mul_le_of_le_one_right (abs_nonneg _) one
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); rw [div_le_iff₀ dp,mul_comm _ d]; exact diff

end Kernel
end SynchronousBinary.Six.ClockIntegral
