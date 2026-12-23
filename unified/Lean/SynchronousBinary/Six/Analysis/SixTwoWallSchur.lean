import SynchronousBinary.Six.Geometry.SixWallRemovalLimit

/-! For positive lengths on opposite sides of the preserved origin, the
limiting pair matrix has identity diagonal and the two ordered off-diagonal
products. The elementary two-by-two determinant factorization reduces its
interaction to the *original* round-trip logarithm. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Set Filter LogTrace ClockIntegral Dispersion
open scoped Matrix Real Ring CStarAlgebra ComplexOrder Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

def box (a b c d : A) : Block (Fin 2) A := block !![a,b;c,d]
private lemma box_mul (a b c d e f g h : A) : box a b c d*box e f g h=box (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  change block ((!![a,b;c,d]:Matrix (Fin 2) (Fin 2) A)*!![e,f;g,h])=_; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
private lemma box_one : box (1:A) 0 0 1=1 := by change block !![(1:A),0;0,1]=block 1; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
private lemma box_zero : box (0:A) 0 0 0=0 := by change block !![(0:A),0;0,0]=block 0; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
private lemma boxTrace (τ : A →L[ℝ] ℝ) (a b c d : A) : amp τ (Fin 2) (box a b c d)=τ a+τ d := by change (∑ i : Fin 2,τ ((!![a,b;c,d]:Matrix (Fin 2) (Fin 2) A) i i))=_; simp [Fin.sum_univ_two]
private lemma lower (b : A) : 1+box 0 0 b 0=box 1 0 b 1 := by rw [←box_one]; change block ((!![(1:A),0;0,1]:Matrix (Fin 2) (Fin 2) A)+!![0,0;b,0])=_; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
private lemma upper (a : A) : 1+box 0 a 0 0=box 1 a 0 1 := by rw [←box_one]; change block ((!![(1:A),0;0,1]:Matrix (Fin 2) (Fin 2) A)+!![0,a;0,0])=_; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
private lemma unitShear (n : Block (Fin 2) A) (z : n*n=0) : IsUnit (1+n) := isUnit_iff_exists_and_exists.mpr ⟨⟨1-n,by noncomm_ring [z]⟩,⟨1-n,by noncomm_ring [z]⟩⟩

private lemma diag_defect (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (c : A) (small : ‖c‖<1) :
    IsUnit (box 1 0 0 (1-c)) ∧ determinant (amp τ (Fin 2)) (box 1 0 0 (1-c))=determinant τ (1-c) := by
  let e : A →⋆ₙₐ[ℂ] Block (Fin 2) A := {
    toFun a := box 0 0 0 a
    map_zero' := box_zero
    map_mul' a b := by rw [box_mul]; simp
    map_add' a b := by change block !![(0:A),0;0,a+b]=block ((!![(0:A),0;0,a]:Matrix (Fin 2) (Fin 2) A)+!![0,0;0,b]); apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
    map_smul' z a := by change block !![(0:A),0;0,z • a]=block (z • (!![(0:A),0;0,a]:Matrix (Fin 2) (Fin 2) A)); apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
    map_star' a := by change block !![(0:A),0;0,star a]=block ((!![(0:A),0;0,a]:Matrix (Fin 2) (Fin 2) A)ᴴ); apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] }
  have n : ‖e c‖<1 := (show ‖e c‖≤‖c‖ from NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le e _)).trans_lt small
  have eq : 1-e c=box 1 0 0 (1-c) := by rw [←box_one]; change block ((!![(1:A),0;0,1]:Matrix (Fin 2) (Fin 2) A)-!![0,0;0,c])=_; apply congrArg block; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  rw [←eq]; refine ⟨(Units.oneSub (e c) n).isUnit,?_⟩
  rw [determinant_series _ (amp_cyclic τ cyc) (amp_hermitian τ herm) _ n,determinant_series _ cyc herm _ small]; congr 1; apply tsum_congr; intro k
  have power : e (c^(k+1))=(e c)^(k+1)      := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ c (k+1),map_mul,ih,←pow_succ]
  rw [←power,show (amp τ (Fin 2)) (e (c^(k+1)))=_ from boxTrace τ 0 0 0 _,map_zero,zero_add]

lemma box_schur (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (a b : A) (small : ‖b*a‖<1) :
    IsUnit (box 1 a b 1) ∧ determinant (amp τ (Fin 2)) (box 1 a b 1)=determinant τ (1-b*a) := by
  let l := box 0 0 b 0; let u := box 0 a 0 0; let d := box 1 0 0 (1-b*a); let σ := amp τ (Fin 2)
  have ll : l*l=0 := by rw [show l*l=_ from box_mul ..]; simp [box_zero]
  have uu : u*u=0 := by rw [show u*u=_ from box_mul ..]; simp [box_zero]
  obtain ⟨ud,dd⟩ := diag_defect τ cyc herm (b*a) small
  have factor : (1+l)*d*(1+u)=box 1 a b 1 := by rw [show 1+l=_ from lower b,show 1+u=_ from upper a,box_mul]; simp only [mul_one,mul_zero,zero_add,zero_mul,add_zero,one_mul]; rw [box_mul]; simp
  refine ⟨factor ▸ ((unitShear l ll).mul ud).mul (unitShear u uu),?_⟩
  rw [←factor,(shear σ (amp_cyclic τ cyc) (amp_hermitian τ herm) uu (by rw [show σ u=_ from boxTrace ..]; simp) ((unitShear l ll).mul ud)).2,(shear σ (amp_cyclic τ cyc) (amp_hermitian τ herm) ll (by rw [show σ l=_ from boxTrace ..]; simp) ud).1]; exact dd

end SynchronousBinary.Six.Path.BlockTrace
