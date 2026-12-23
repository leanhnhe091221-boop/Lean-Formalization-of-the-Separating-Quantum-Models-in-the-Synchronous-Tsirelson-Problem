import SynchronousBinary.Six.Analysis.SixTridiagonalNorm

/-! Uniform operator-norm comparison of the weighted finite path with its
constant-coefficient counterpart, retaining *the same two-sided deletions*. This estimate has no
factor equal to the length of the interval; summing its trace costs only one
factor of the site count. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path
open Finset Matrix Real Flow Coefficient BlockTrace
open scoped Real CStarAlgebra ComplexOrder MatrixOrder Matrix Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

def constantPath (s : Fin n→SiteData (1:A)) (θ : ℝ) :=
  let P := Matrix.diagonal fun i=>(s i).keep; let U := upper fun _ : Fin n=>(1:A)
  P*((-2*cos θ) • (1:Matrix (Fin n) (Fin n) A)+(U+star U))*P

lemma normalized_interval [NeZero n] (s : Fin n→SiteData (1:A)) (d θ c μ ν : ℝ) (cp : 0<c) (mu : 0≤μ) (nu : 0≤ν)
    (bits : ∀ i t,(s i).bit t=0 ∨ (s i).bit t=1)
    (massErr : ∀ i j,|mass ((s i).x j)/c-1|≤μ) (edgeErr : ∀ i j,|Coefficient.edge ((s i).x j) d/c-1|≤ν) :
    ‖c⁻¹ • block (weighted s d θ)-block (constantPath s θ)‖≤2*μ+2*ν := by
  let P := block (Matrix.diagonal fun i=>(s i).keep); let a := -2*cos θ
  let v := fun i : Fin n=>(s i).pvm.field (fun j=>mass ((s i).x j)/c-1)
  let w := fun i : Fin n=>(s i).pvm.field (fun j=>Coefficient.edge ((s i).x j) d/c-1)
  let U := upper (fun i=>(s i).weight d); let O := upper (fun _ : Fin n=>(1:A))
  have np : ‖P‖≤1 := diag_norm_le _ zero_le_one (fun i=>IsStarProjection.norm_le _ ((s i).keep_eq (bits i)))
  have data (i : Fin n) (f : (s i).Label→ℝ) : c⁻¹ • (s i).pvm.field f-1=(s i).pvm.field (fun j=>f j/c-1) := by
    rw [show c⁻¹ • (s i).pvm.field f-1=c⁻¹ • (s i).pvm.field f-∑ j,(s i).pvm.proj j from congrArg (fun z : A=>c⁻¹ • (s i).pvm.field f-z) (s i).pvm.total.symm]; dsimp [CornerPVM.field]; rw [Finset.smul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro j _; rw [smul_smul,sub_smul,one_smul,div_eq_inv_mul]
  have massD : c⁻¹ • Matrix.diagonal (fun i=>(s i).pvm.field (fun j=>mass ((s i).x j)))-(1:Matrix (Fin n) (Fin n) A)=Matrix.diagonal v := by
    apply Matrix.ext; intro i j; rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,Matrix.one_apply]; by_cases e : i=j
    · subst j; simp only [if_true,eq_self]; exact data i _
    · simp [e]
  have upperD : c⁻¹ • U-O=upper w := by
    apply Matrix.ext; intro i j; change c⁻¹ • (if i.val+1=j.val then (s j).weight d else 0)-(if i.val+1=j.val then 1 else 0)=_; rw [upper]; by_cases e : i.val+1=j.val
    · simp only [if_pos e]; exact data j (fun k=>Coefficient.edge ((s j).x k) d)
    · simp [e]
  let H := a • block (Matrix.diagonal v)+(block (upper w)+star (block (upper w)))
  have split : c⁻¹ • block (weighted s d θ)-block (constantPath s θ)=P*H*P := by
    have adj : c⁻¹ • (U+star U)-(O+star O)=upper w+star (upper w) := by rw [←upperD]; simp only [smul_add,star_sub,star_smul,star_trivial]; abel
    have diagEq : c⁻¹ • (a • Matrix.diagonal (fun i=>(s i).pvm.field (fun j=>mass ((s i).x j))))-a • (1:Matrix (Fin n) (Fin n) A)=a • Matrix.diagonal v := by rw [←massD,smul_sub,smul_comm c⁻¹ a]
    have raw : c⁻¹ • weighted s d θ-constantPath s θ=Matrix.diagonal (fun i=>(s i).keep)*(a • Matrix.diagonal v+(upper w+star (upper w)))*Matrix.diagonal (fun i=>(s i).keep) := by
      rw [weighted_formula]; dsimp only [constantPath]; let Q := Matrix.diagonal (fun i=>(s i).keep); let M := Matrix.diagonal (fun i=>(s i).pvm.field (fun j=>mass ((s i).x j)))
      change c⁻¹ • (Q*(a • M+(U+star U))*Q)-Q*(a • 1+(O+star O))*Q=_
      rw [←smul_mul_assoc,←mul_smul_comm,←sub_mul,←mul_sub,smul_add]; apply congrArg (·*Q); apply congrArg (Q*·)
      rw [show c⁻¹ • (a • M)+c⁻¹ • (U+star U)-(a • 1+(O+star O))=(c⁻¹ • (a • M)-a • 1)+(c⁻¹ • (U+star U)-(O+star O)) by abel,diagEq,adj]
    exact congrArg block raw
  have bu := upper_norm_le w nu (fun i=>(s i).field_bound _ nu (edgeErr i)); have bd := diag_norm_le v mu (fun i=>(s i).field_bound _ mu (massErr i))
  have ca : ‖a‖≤2 := by change |(-2:ℝ)*cos θ|≤2; rw [abs_mul]; norm_num; linarith only [Real.abs_cos_le_one θ]
  have hh : ‖H‖≤2*μ+2*ν := by
    apply (norm_add_le ..).trans; rw [norm_smul]; have add := norm_add_le (block (upper w)) (star (block (upper w))); rw [norm_star] at add
    linarith only [mul_le_mul ca bd (norm_nonneg _) (by norm_num),add,bu]
  rw [split]; exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) np).trans ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) np).trans hh)))

end SynchronousBinary.Six.Path
