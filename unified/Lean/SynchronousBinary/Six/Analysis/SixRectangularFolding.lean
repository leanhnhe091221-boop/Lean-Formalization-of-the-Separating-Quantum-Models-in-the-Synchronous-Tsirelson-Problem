import SynchronousBinary.Six.Analysis.SixFoldedMajorant

/-! Unnormalized matrix traces and isometric rectangular folding over the
same coefficient C*-algebra. The site and label trace divisors never change. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix LogTrace Filter Set
open scoped ComplexOrder CStarAlgebra Classical Topology Ring
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev Block (i A : Type) := CStarMatrix i i A
abbrev block (m : Matrix I I A) : Block I A := CStarMatrix.ofMatrixStarAlgEquiv m
abbrev entries (x : Block I A) : Matrix I I A := (CStarMatrix.ofMatrixStarAlgEquiv : Matrix I I A ≃⋆ₐ[ℂ] Block I A).symm x

variable (τ : A →L[ℝ] ℝ)
def amp (I : Type) [Fintype I] [DecidableEq I] : Block I A →L[ℝ] ℝ where
  toFun x := ∑ i,τ (x i i)
  map_add' _ _ := by simp only [CStarMatrix.add_apply,map_add,sum_add_distrib]
  map_smul' s x := by change (∑ i,τ (s • x i i))=s*(∑ i,τ (x i i)); simp only [map_smul,smul_eq_mul,mul_sum]
  cont := by apply continuous_finsetSum; intro i _; exact τ.continuous.comp ((continuous_apply i).comp ((continuous_apply i).comp (CStarMatrix.ofMatrixL (m:=I) (n:=I) (A:=A)).symm.continuous))

/-- Rectangular cyclic trace, including the case of two different site sets. -/
lemma rect (cyc : ∀ a b,τ (a*b)=τ (b*a)) (X : Matrix I J A) (Y : Matrix J I A) : amp τ I (block (X*Y))=amp τ J (block (Y*X)) := by
  change (∑ i,τ ((X*Y) i i))=∑ j,τ ((Y*X) j j); simp only [Matrix.mul_apply,map_sum]; rw [sum_comm]; exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>cyc _ _))
lemma amp_cyclic (cyc : ∀ a b,τ (a*b)=τ (b*a)) (X Y : Block I A) : amp τ I (X*Y)=amp τ I (Y*X) := rect τ cyc (entries X) (entries Y)
lemma amp_hermitian (h : ∀ b,τ (star b)=τ b) (x : Block I A) : amp τ I (star x)=amp τ I x := by
  change (∑ i,τ (star (x i i)))=_; simp only [h]; rfl
lemma amp_mono (h : Monotone τ) : Monotone (amp τ I) := by
  have pos (x : Block I A) (hx : 0≤x) : 0≤amp τ I x := by
    let y := CFC.sqrt x; have e : star y*y=x := by rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hx]
    rw [←e]; change 0≤∑ i,τ ((star y*y) i i); apply sum_nonneg; intro i _; rw [CStarMatrix.mul_apply,map_sum]; apply sum_nonneg; intro j _
    exact (show τ 0=0 from map_zero _) ▸ h (star_mul_self_nonneg (y j i))
  intro x y hxy; apply sub_nonneg.mp; rw [←map_sub]; exact pos (y-x) (sub_nonneg.mpr hxy)
lemma amp_one (u : τ 1=1) : amp τ I 1=Fintype.card I := by change (∑ i,τ ((1:Matrix I I A) i i))=_; simp [u]

def rectFold (V : Matrix I J A) (iso : Vᴴ*V=1) : Folding (block (V*Vᴴ)) (Block J A) where
  embed := {
    toFun b := block (V*entries b*Vᴴ)
    map_zero' := by change block (V*0*Vᴴ)=0; simp
    map_mul' a b := by change block (V*(entries a*entries b)*Vᴴ)=block ((V*entries a*Vᴴ)*(V*entries b*Vᴴ)); apply congrArg block; simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc Vᴴ V,iso,Matrix.one_mul]
    map_add' a b := by change block (V*(entries a+entries b)*Vᴴ)=_; rw [Matrix.mul_add,Matrix.add_mul]; exact map_add _ _ _
    map_smul' c b := by change block (V*(c • entries b)*Vᴴ)=_; rw [Matrix.mul_smul,Matrix.smul_mul]; exact map_smul _ _ _
    map_star' b := by change block (V*(entries b)ᴴ*Vᴴ)=block ((V*entries b*Vᴴ)ᴴ); rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] }
  project := {
    toFun a := block (Vᴴ*entries a*V)
    map_add' a b := by change block (Vᴴ*(entries a+entries b)*V)=_; rw [Matrix.mul_add,Matrix.add_mul]; exact map_add _ _ _
    map_smul' c a := by change block (Vᴴ*(c • entries a)*V)=_; rw [Matrix.mul_smul,Matrix.smul_mul]; exact map_smul _ _ _
    cont := by change Continuous (fun x : Block I A=>CStarMatrix.ofMatrixL (Vᴴ*(CStarMatrix.ofMatrixL.symm x)*V)); apply CStarMatrix.ofMatrixL.continuous.comp; fun_prop }
  unit := by change block (V*(1:Matrix J J A)*Vᴴ)=_; rw [Matrix.mul_one]
  back b := by change block (Vᴴ*(V*entries b*Vᴴ)*V)=b; simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc Vᴴ V,iso,Matrix.one_mul,Matrix.mul_one]; rfl
  cut a := by change block (V*(Vᴴ*entries a*V)*Vᴴ)=block ((V*Vᴴ)*entries a*(V*Vᴴ)); congr 1; simp only [Matrix.mul_assoc]

lemma rect_proj (V : Matrix I J A) (iso : Vᴴ*V=1) : IsStarProjection (block (V*Vᴴ)) := by
  constructor
  · change block ((V*Vᴴ)*(V*Vᴴ))=block (V*Vᴴ); congr 1; rw [Matrix.mul_assoc,←Matrix.mul_assoc Vᴴ V,iso,Matrix.one_mul]
  · change block ((V*Vᴴ)ᴴ)=block (V*Vᴴ); rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
lemma rect_trace (cyc : ∀ a b,τ (a*b)=τ (b*a)) (V : Matrix I J A) (iso : Vᴴ*V=1) (b : Block J A) : amp τ I ((rectFold V iso).embed b)=amp τ J b := by
  change amp τ I (block ((V*entries b)*Vᴴ))=_; rw [rect τ cyc,←Matrix.mul_assoc,iso,Matrix.one_mul]; rfl

end SynchronousBinary.Six.Path.BlockTrace
