import SynchronousBinary.Six.Pencils.SixResolventBounds
import SynchronousBinary.Six.Clocks.SixPathInteraction

/-! The finite Dirichlet resolvent differs from the free Green kernel by
exactly two endpoint defects. Their contribution is bounded by the resolvent
norm, independently of the total path length. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.WallRemoval
open Real Complex Finset MatrixAnalysis Matrix LogTrace Walls
open scoped Real Ring CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

def kernel (m : ℕ) (z : ℂ) : CMatrix m := fun i j=>green z ((i.val:ℤ)-j.val)
def residual (m : ℕ) (z : ℂ) : CMatrix m := fun i j=>(if i.val=0 then green z (-1-(j.val:ℤ)) else 0)+(if i.val+1=m then green z ((m:ℤ)-j.val) else 0)

def pencil (m : ℕ) (θ y : ℝ) := shift (hamiltonian m θ) y
def inverse (m : ℕ) (θ y : ℝ) := (pencil m θ y)⁻¹ʳ
lemma free_sa (m : ℕ) (θ : ℝ) : IsSelfAdjoint (hamiltonian m θ) := by
  change star (up m+star (up m)-((2*Real.cos θ:ℝ):ℂ) • 1)=_; simp only [star_sub,star_add,star_star,star_smul,Complex.star_def,Complex.conj_ofReal,star_one,hamiltonian,add_comm]

private lemma up_kernel {m : ℕ} (z : ℂ) (i j : Fin m) : (up m*kernel m z) i j+(if i.val+1=m then green z ((m:ℤ)-j.val) else 0)=green z (((i.val:ℤ)-j.val)+1) := by
  rw [Matrix.mul_apply]; by_cases h : i.val+1<m
  · let k : Fin m := ⟨i.val+1,h⟩; rw [sum_eq_single k]
    · rw [show up m i k=1 by rw [up,if_pos rfl],one_mul,if_neg (by omega),add_zero]; dsimp [kernel,k]; congr 1; omega
    · intro a _ ne; rw [up,if_neg (fun q=>ne (Fin.ext q.symm)),zero_mul]
    · simp
  · rw [sum_eq_zero (fun k _=>by rw [up,if_neg (by omega : i.val+1≠k.val),zero_mul]),zero_add,if_pos (by omega)]; congr 1; omega
private lemma down_kernel {m : ℕ} (z : ℂ) (i j : Fin m) : (star (up m)*kernel m z) i j+(if i.val=0 then green z (-1-(j.val:ℤ)) else 0)=green z (((i.val:ℤ)-j.val)-1) := by
  rw [Matrix.mul_apply]; simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,up,apply_ite star,star_one,star_zero]
  by_cases h : i.val=0
  · rw [sum_eq_zero (fun k _=>by rw [if_neg (by omega : k.val+1≠i.val),zero_mul]),zero_add,if_pos h]; congr 1; omega
  · let k : Fin m := ⟨i.val-1,by omega⟩; have pred : k.val+1=i.val := by dsimp [k]; omega
    rw [sum_eq_single k]
    · rw [if_pos pred,one_mul,if_neg h,add_zero]; change green z ((k.val:ℤ)-j.val)=_; congr 1; omega
    · intro a _ ne; rw [if_neg (fun e=>ne (Fin.ext (by omega))),zero_mul]
    · simp

lemma defect {m : ℕ} (z : ℂ) {θ y : ℝ} (h0 : z≠0) (hg : z⁻¹-z≠0) (disp : z+z⁻¹=(2*Real.cos θ:ℝ)+(y:ℂ)*Complex.I) :
    pencil m θ y*kernel m z=1+residual m z := by
  let u := up m; let c := ((2*Real.cos θ:ℝ):ℂ); let e := (y:ℂ)*Complex.I
  have id : pencil m θ y=(z+z⁻¹) • (1:CMatrix m)-(u+star u) := by change e • 1-(u+star u-c • 1)=_; rw [disp,add_smul]; abel
  apply Matrix.ext; intro i j; rw [id,sub_mul,smul_mul_assoc,one_mul,add_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply]
  have r := green_recurrence z h0 hg ((i.val:ℤ)-j.val)
  have unit : (1:CMatrix m) i j=(if (i.val:ℤ)-j.val=0 then 1 else 0) := by rw [Matrix.one_apply]; split_ifs <;> first | rfl | exfalso; omega
  rw [unit]; change (z+z⁻¹)*green z ((i.val:ℤ)-j.val)-(_+_) = _+(_+_)
  linear_combination r - down_kernel z i j - up_kernel z i j

lemma resolvent_entry {m : ℕ} (θ : ℝ) {y : ℝ} (hy : 0<y) (i j : Fin m) : ‖inverse m θ y i j‖≤y⁻¹ := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  let M := inverse m θ y; let T := (Matrix.toEuclideanLin M).toContinuousLinearMap; let x := EuclideanSpace.single j (1:ℂ)
  have e : (T x).ofLp i=M i j := by change ((Matrix.toEuclideanLin M) x).ofLp i=_; rw [Matrix.toLpLin_apply]; change M.mulVec (Pi.single j 1) i=_; rw [Matrix.mulVec_single_one]; rfl
  have bound := (PiLp.norm_apply_le (T x) i).trans (T.le_opNorm x)
  rw [e,show ‖x‖=1 by simp [x],mul_one,show ‖T‖= ‖M‖ from (Matrix.l2_opNorm_def M).symm] at bound
  exact bound.trans (resolvent_norm (hamiltonian m θ) (free_sa _ _) hy)

lemma interior_error {m : ℕ} {θ y : ℝ} (hy : 0<y) (z : ℂ) (h0 : z≠0) (hs : ‖z‖<1) (disp : z+z⁻¹=(2*Real.cos θ:ℝ)+(y:ℂ)*Complex.I) (i j : Fin m) :
    ‖inverse m θ y i j-kernel m z i j‖≤y⁻¹*‖(z⁻¹-z)⁻¹‖*(‖z‖^(j.val+1)+‖z‖^(m-j.val)) := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  have hg : z⁻¹-z≠0 := by
    intro eq; have e := congrArg norm (sub_eq_zero.mp eq); rw [norm_inv] at e; have n0 := norm_pos_iff.mpr h0
    have p := inv_mul_cancel₀ n0.ne'; rw [e] at p; nlinarith only [p,mul_lt_one_of_nonneg_of_lt_one_left n0.le hs hs.le]
  let R := inverse m θ y; let D := residual m z; let G := kernel m z
  have v : G=R+R*D := by
    have e := congrArg (fun x=>R*x) (defect (m:=m) z h0 hg disp); change R*(pencil m θ y*G)=R*(1+D) at e
    rw [←mul_assoc,show R*pencil m θ y=1 from Ring.inverse_mul_cancel (pencil m θ y) (shift_unit (free_sa _ _) hy),one_mul,mul_add,mul_one] at e; exact e
  have neg : R i j-G i j= -(R*D) i j := by have e := congrArg (fun x : CMatrix m=>x i j) v; change G i j=R i j+(R*D) i j at e; linear_combination -e
  change ‖R i j-G i j‖≤_; rw [neg,norm_neg,Matrix.mul_apply]; have mp : 0<m := Nat.zero_lt_of_lt i.isLt
  let a : Fin m := ⟨0,mp⟩; let b : Fin m := ⟨m-1,by omega⟩
  have d (k : Fin m) : R i k*D k j=(if k=a then R i a*green z (-1-(j.val:ℤ)) else 0)+(if k=b then R i b*green z ((m:ℤ)-j.val) else 0) := by
    change _*((if k.val=0 then _ else 0)+(if k.val+1=m then _ else 0))=_; rw [mul_add]; congr 1
    · have eq : k.val=0 ↔ k=a := ⟨fun t=>Fin.ext t,congrArg Fin.val⟩
      simp only [eq]; by_cases e : k=a <;> simp only [e,if_true,if_false,mul_zero]
    · have end' : k.val+1=m ↔ k=b := by
        constructor
        · intro h; apply Fin.ext; dsimp [b]; omega
        · rintro rfl; dsimp [b]; omega
      simp only [end']; by_cases e : k=b <;> simp only [e,if_true,if_false,mul_zero]
  simp_rw [d]; rw [sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']; simp only [mem_univ,if_true]
  have n (k : ℤ) : ‖green z k‖= ‖(z⁻¹-z)⁻¹‖*‖z‖^k.natAbs := by simp [green]
  refine (norm_add_le ..).trans ?_; rw [norm_mul,norm_mul,n,n,show (-1-(j.val:ℤ)).natAbs=j.val+1 by omega,show ((m:ℤ)-j.val).natAbs=m-j.val by omega]
  calc _ ≤ y⁻¹*(‖(z⁻¹-z)⁻¹‖*‖z‖^(j.val+1))+y⁻¹*(‖(z⁻¹-z)⁻¹‖*‖z‖^(m-j.val)) := add_le_add (mul_le_mul_of_nonneg_right (resolvent_entry θ hy i a) (by positivity)) (mul_le_mul_of_nonneg_right (resolvent_entry θ hy i b) (by positivity))
       _ = _ := by ring

end SynchronousBinary.Six.Path.WallRemoval
