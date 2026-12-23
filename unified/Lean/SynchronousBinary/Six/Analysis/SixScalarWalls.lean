import SynchronousBinary.Six.Clocks.SixFiniteClockPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Dirichlet walls on a scalar finite interval. The sine eigenvectors are
proved to span (their eigenvalues are distinct); thus the trigonometric sum
below is the *actual* unnormalized positive-part trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Walls
open Front MatrixAnalysis Matrix Finset Real
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real Classical

def angle {m : ℕ} (i : Fin m) : ℝ := π*(i.val+1)/(m+1)
def eigen {m : ℕ} (θ : ℝ) (i : Fin m) : ℝ := 2*(cos (angle i)-cos θ)
def up (m : ℕ) : CMatrix m := fun i j=>if i.val+1=j.val then 1 else 0
def hamiltonian (m : ℕ) (θ : ℝ) : CMatrix m := up m+star (up m)-((2*cos θ:ℝ):ℂ) • 1
def sine (m : ℕ) : CMatrix m := fun i j=>(Real.sin ((i.val+1)*angle j):ℝ)
def wall (n : ℕ) (θ : ℝ) := ∑ j : Fin (n-1),(eigen θ j)⁺
lemma angle_range {m : ℕ} (i : Fin m) : 0<angle i ∧ angle i<π := by
  constructor; · dsimp [angle]; positivity
  · rw [angle,div_lt_iff₀ (by positivity : 0<(m:ℝ)+1)]; exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right i.isLt 1) Real.pi_pos
lemma injective_eigen (m : ℕ) (θ : ℝ) : Function.Injective (fun j : Fin m=>(eigen θ j:ℂ)) := by
  intro i j eq; have e : eigen θ i=eigen θ j := Complex.ofReal_injective eq
  have phase := Real.injOn_cos (Set.mem_Icc.mpr ⟨(angle_range i).1.le,(angle_range i).2.le⟩) (Set.mem_Icc.mpr ⟨(angle_range j).1.le,(angle_range j).2.le⟩) (by dsimp [eigen] at e; linarith : cos (angle i)=cos (angle j))
  have mul := (div_left_inj' (by positivity : (m:ℝ)+1≠0)).mp phase; have h := mul_left_cancel₀ Real.pi_pos.ne' mul
  apply Fin.ext; have val : (i.val:ℝ)=j.val := by linarith only [h]
  exact_mod_cast val

private lemma upper_sine {m : ℕ} (i j : Fin m) : ((up m)*sine m) i j=(Real.sin ((i.val+2)*angle j):ℝ) := by
  rw [Matrix.mul_apply]; change (∑ k : Fin m,(if i.val+1=k.val then (1:ℂ) else 0)*sine m k j)=_
  by_cases h : i.val+1<m
  · let l : Fin m := ⟨i.val+1,h⟩; rw [sum_eq_single l]
    · rw [if_pos rfl,one_mul]; change ((Real.sin ((((i.val+1:ℕ):ℝ)+1)*angle j):ℝ):ℂ)=_; push_cast; ring_nf
    · intro k _ ne; rw [if_neg (fun e=>ne (Fin.ext e.symm)),zero_mul]
    · simp
  · have end' : i.val+1=m := by omega
    rw [sum_eq_zero (fun k _=>by rw [if_neg (by omega : i.val+1≠k.val),zero_mul])]
    have phi : ((i.val:ℝ)+2)*angle j=(j.val+1:ℕ)*π := by
      rw [angle]; have e : (i.val:ℝ)+1=m := by exact_mod_cast end'
      rw [show (i.val:ℝ)+2=m+1 by linarith]; push_cast; field_simp
    rw [phi,Real.sin_nat_mul_pi,Complex.ofReal_zero]

private lemma lower_sine {m : ℕ} (i j : Fin m) : (star (up m)*sine m) i j=(Real.sin ((i.val:ℝ)*angle j):ℝ) := by
  rw [Matrix.mul_apply]; simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,up,apply_ite star,star_one,star_zero]
  by_cases h : i.val=0
  · rw [h, sum_eq_zero (fun k _=>by simp),Nat.cast_zero,zero_mul,Real.sin_zero,Complex.ofReal_zero]
  · let k : Fin m := ⟨i.val-1,by omega⟩; have eq : k.val+1=i.val := by dsimp [k]; omega
    rw [sum_eq_single k]
    · rw [if_pos eq,one_mul]; change ((Real.sin (((k.val:ℝ)+1)*angle j):ℝ):ℂ)=_; rw [show (k.val:ℝ)+1=i.val by exact_mod_cast eq]
    · intro t _ ne; rw [if_neg (fun e=>ne (Fin.ext (by omega))),zero_mul]
    · simp

lemma eigen_matrix (m : ℕ) (θ : ℝ) : hamiltonian m θ*sine m=sine m*Matrix.diagonal (fun j=>(eigen θ j:ℂ)) := by
  apply Matrix.ext; intro i j; rw [hamiltonian,sub_mul,add_mul,smul_mul_assoc,one_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,upper_sine,lower_sine,Matrix.mul_diagonal]
  change (_:ℂ)+_-(_*sine m i j)=sine m i j*_
  have e := Real.sin_add_sin (((i.val:ℝ)+2)*angle j) ((i.val:ℝ)*angle j)
  rw [show (((i.val:ℝ)+2)*angle j+i.val*angle j)/2=(i.val+1)*angle j by ring,show (((i.val:ℝ)+2)*angle j-i.val*angle j)/2=angle j by ring] at e
  have h : sin (((i.val:ℝ)+2)*angle j)+sin ((i.val:ℝ)*angle j)-2*cos θ*sin (((i.val:ℝ)+1)*angle j)=sin (((i.val:ℝ)+1)*angle j)*(2*(cos (angle j)-cos θ)) := by linarith only [e]
  simpa only [sine,eigen,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat] using congrArg Complex.ofReal h

lemma sine_unit (m : ℕ) (θ : ℝ) : IsUnit (sine m) := by
  apply linearIndependent_cols_iff_isUnit.mp
  apply Module.End.eigenvectors_linearIndependent' (hamiltonian m θ).toLin' _ (injective_eigen m θ)
  intro i; constructor
  · rw [Module.End.mem_eigenspace_iff]; funext j; change ((hamiltonian m θ)*(sine m)) j i=(eigen θ i:ℂ)*sine m j i
    rw [eigen_matrix,Matrix.mul_diagonal,mul_comm]
  · let j : Fin m := ⟨0,Nat.zero_lt_of_lt i.isLt⟩; intro zero; have e := congrFun zero j; change ((sin (((j.val:ℝ)+1)*angle i):ℝ):ℂ)=0 at e
    have p := angle_range i; simp only [j, Nat.cast_zero, zero_add,one_mul,Complex.ofReal_eq_zero] at e; exact (Real.sin_pos_of_pos_of_lt_pi p.1 p.2).ne' e

lemma wall_trace (m : ℕ) (θ : ℝ) : ((hamiltonian m θ)⁺).trace.re=wall (m+1) θ := by
  let H := hamiltonian m θ; let V := sine m
  have sa : IsSelfAdjoint H := by change star (up m+star (up m)-((2*cos θ:ℝ):ℂ) • 1)=hamiltonian m θ; simp only [star_sub,star_add,star_star,star_smul,Complex.star_def,Complex.conj_ofReal,star_one,add_comm,hamiltonian]
  let f := fun x : ℝ=>x⁺
  have h : H⁺*V=V*Matrix.diagonal (fun i : Fin m=>(((eigen θ i)⁺:ℝ):ℂ)) := by
    apply Matrix.ext; intro i j
    let S : CMatrix m := fun p q=>if q=j then V p j else 0
    have ev : H*S=(eigen θ j) • S := by
      apply Matrix.ext; intro a b; by_cases eq : b=j
      · subst b; rw [Matrix.mul_apply,Matrix.smul_apply]; simp only [S,if_true]; change (H*V) a j=(eigen θ j:ℂ)*V a j; rw [show H*V=_ from eigen_matrix m θ,Matrix.mul_diagonal,mul_comm]
      · rw [Matrix.mul_apply,Matrix.smul_apply]; simp [S,eq]
    have e := congrArg (fun x : CMatrix m=>x i j) (cfc_column H S sa (eigen θ j) ev f (by fun_prop))
    change (H⁺*V) i j=_; rw [CFC.posPart_def,cfcₙ_eq_cfc,Matrix.mul_apply,Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.smul_apply, S, if_true, Algebra.smul_def, f] at e
    exact e.trans (mul_comm _ _)
  obtain ⟨v,hv⟩ := sine_unit m θ
  have d : H⁺=V*Matrix.diagonal (fun i : Fin m=>(((eigen θ i)⁺:ℝ):ℂ))*↑v⁻¹ := by rw [←h,show V=↑v from hv.symm,mul_assoc,Units.mul_inv,mul_one]
  change H⁺.trace.re=wall (m+1) θ; rw [d,Matrix.trace_mul_comm,←mul_assoc,show V=↑v from hv.symm,Units.inv_mul,one_mul,Matrix.trace_diagonal,Complex.re_sum]; simp [wall]
end SynchronousBinary.Six.Walls
