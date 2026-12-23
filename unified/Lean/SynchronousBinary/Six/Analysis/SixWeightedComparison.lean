import SynchronousBinary.Six.Geometry.SixCoefficientBounds

/-! Selecting the sign and potential of the manuscript's weighted Jacobi
matrix from the finite comparison. The two tracial models use the same
cutoff, bias and weights, and the positive scalar multiplier is cancelled. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path
open Flow Front Finset Matrix Coefficient
open scoped CStarAlgebra ComplexOrder Classical
variable {A : Type*} [CStarAlgebra A] {e : A} {K : ℕ}
def weighted (s : Fin K → SiteData e) (d θ : ℝ) := pathMatrix s d (-1) 0 (2*Real.cos θ) (-(2*Real.cos θ))

lemma weighted_formula (s : Fin K → SiteData e) (d θ : ℝ) :
    let P := Matrix.diagonal fun n=>(s n).keep; let U := upper fun n=>(s n).weight d
    weighted s d θ=P*( (-2*Real.cos θ) • Matrix.diagonal (fun n=>(s n).pvm.field (fun i=>mass ((s n).x i)))+(U+star U))*P := by
  let c := 2*Real.cos θ
  have atSite (n) : (s n).potential 0 c (-c)=(-c) • (s n).pvm.field (fun i=>mass ((s n).x i)) := by
    simp only [SiteData.potential,CornerPVM.field,Finset.smul_sum,smul_smul,zero_add]; apply sum_congr rfl; intro i _; congr 1
    rw [mass_eq ((s n).lower i).ne']; ring
  have diag : Matrix.diagonal (fun n=>(s n).potential 0 c (-c))=(-c) • Matrix.diagonal (fun n=>(s n).pvm.field (fun i=>mass ((s n).x i))) := by rw [←diagonal_smul]; congr 1; funext n; exact atSite n
  dsimp only [weighted,pathMatrix]; change _= _*((-2*Real.cos θ) • _+_)*_; rw [diag,neg_one_smul,sub_neg_eq_add]; rw [neg_mul]

lemma weighted_rescale (s : Fin K→SiteData e) (d θ q : ℝ) : pathMatrix s d (-q) 0 (q*(2*Real.cos θ)) (-(q*(2*Real.cos θ)))=q • weighted s d θ := by
  let c := 2*Real.cos θ
  have pot (n) : (s n).potential 0 (q*c) (-(q*c))=q • (s n).potential 0 c (-c) := by
    simp only [SiteData.potential,CornerPVM.field,Finset.smul_sum,smul_smul]; apply sum_congr rfl; intro i _; congr 1; ring
  have diag : Matrix.diagonal (fun n=>(s n).potential 0 (q*c) (-(q*c)))=q • Matrix.diagonal (fun n=>(s n).potential 0 c (-c)) := by rw [←diagonal_smul]; congr 1; funext n; exact pot n
  let P := Matrix.diagonal fun n=>(s n).keep; let U := upper fun n=>(s n).weight d
  change P*(_-(-q) • (U+star U))*P=q • (P*(_-(-1:ℝ) • (U+star U))*P)
  rw [diag,neg_smul,neg_one_smul,sub_neg_eq_add,sub_neg_eq_add,←smul_add,mul_smul_comm,smul_mul_assoc]

variable [PartialOrder A] [StarOrderedRing A]
lemma arrayScore_smul {I : Type} [Fintype I] [DecidableEq I] (τ : A →ₗ[ℝ] ℝ) (x : Matrix I I A) {q : ℝ} (q0 : 0≤q) : arrayScore τ (q • x)=q*arrayScore τ x := by
  let Φ : Matrix I I A ≃⋆ₐ[ℂ] CStarMatrix I I A := CStarMatrix.ofMatrixStarAlgEquiv
  have e : Φ (q • x)=q • Φ x := by rw [←Complex.coe_smul, map_smul,Complex.coe_smul]
  have ec (Z : CStarMatrix I I A) : Φ.symm (q • Z)=q • Φ.symm Z := by rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [arrayScore,arrayPos]; change (∑ i,τ (Φ.symm (Φ (q • x))⁺ i i))=_; rw [e,CFC.posPart_smul_of_nonneg q0,ec]; simp only [Matrix.smul_apply,map_smul,smul_eq_mul,mul_sum]; rfl
end SynchronousBinary.Six.Path

namespace SynchronousBinary.Six.Word.Atlas
open Front SynchronousBinary.Six.Path MatrixAnalysis
open scoped CStarAlgebra ComplexOrder Matrix.Norms.L2Operator MatrixOrder Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)

/-- The normalized positive-part comparison needed by localization. No
assumption about optimality, dimension, or commutation of either PVM pair. -/
theorem weighted_comparison (B : FiniteModel) (F : Resolution S (Coeff B)) (E : Resolution T (Coeff B)) {M d : ℝ} {a : ℕ} (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M) (d0 : 0<d)
    (cmp : ∀ v c f g : ℝ,0<v → v<1 → v≠1/2 → A.FiniteComparison i₀ j₀ B F E M d a ak mp bounds (v*(-(v*(1-v))*W.gamma⁻¹/d)) c f g) (θ : ℝ) :
    let C := A.chart i₀ j₀ a M ak mp bounds
    ∀ β : ℝ,β<arrayScore (realPartTrace B.trace.toLinearMap) (weighted (C.sites (fullPVM F) (fullPVM E) i₀ j₀) d θ) →
      ∃ r : ℕ,0<r ∧ ∃ (F' : Resolution S (CMatrix r)) (E' : Resolution T (CMatrix r)),β<arrayScore (mTrace r) (weighted (C.sites (fullPVM F') (fullPVM E') i₀ j₀) d θ) := by
  let v := (1/3:ℝ); let q := v*(v*(1-v))*W.gamma⁻¹/d
  have zpos := zero_lt_one.trans W.gamma_spec.1; have qp : 0<q := by dsimp [q,v]; positivity
  have neg : v*(-(v*(1-v))*W.gamma⁻¹/d)= -q := by dsimp [q]; ring
  let C := A.chart i₀ j₀ a M ak mp bounds; let c := q*(2*Real.cos θ)
  have h := cmp v 0 c (-c) (by norm_num [v]) (by norm_num [v]) (by norm_num [v]); rw [neg] at h
  dsimp only; intro β win; change β<arrayScore _ (weighted _ d θ) at win
  have src := mul_lt_mul_of_pos_left win qp
  let s := C.sites (fullPVM F) (fullPVM E) i₀ j₀
  have sa := path_selfAdjoint (e:=(1:Coeff B)) (show IsSelfAdjoint (1:Coeff B) from star_one _) s d (-q) 0 c (-c)
  have high : q*β<positiveScore (realPartTrace B.trace.toLinearMap) (pathMatrix s d (-q) 0 c (-c)) := by rw [arrays_agree _ _ sa,show pathMatrix s d (-q) 0 c (-c)=_ from weighted_rescale s d θ q,arrayScore_smul _ _ qp.le]; exact src
  obtain ⟨r,rpos,f,g,gt⟩ := h (q*β) high
  refine ⟨r,rpos,f,g,?_⟩; change q*β<arrayScore _ (pathMatrix _ d (-q) _ _ _) at gt; dsimp only [c] at gt; rw [weighted_rescale,arrayScore_smul _ _ qp.le] at gt
  exact (mul_lt_mul_iff_right₀ qp).mp gt
end SynchronousBinary.Six.Word.Atlas
