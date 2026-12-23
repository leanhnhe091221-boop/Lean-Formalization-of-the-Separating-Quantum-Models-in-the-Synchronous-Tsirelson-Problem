import SynchronousBinary.Six.Analysis.SixSiteTrace
import SynchronousBinary.Six.Analysis.SixRecoveredLabels

/-! Evaluation of the actual finite path coefficients against a label PVM.
The formulas apply on a rectangular column into the level, with no commutation
between the diagonal algebras used at different sites. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Flow.CornerPVM
open Finset
open scoped CStarAlgebra Classical
variable {I A : Type*} [Fintype I] [CStarAlgebra A] {e : A} (F : CornerPVM e I)
lemma left (i : I) : e*F.proj i=F.proj i := by
  calc _ = (∑ j,F.proj j)*F.proj i := congrArg (·*F.proj i) F.total.symm
       _ = _ := by rw [sum_mul,sum_eq_single i]
                   · exact (F.projection i).isIdempotentElem.eq
                   · intro j _ ne; exact F.orth ne
                   · simp
lemma right (eP : IsSelfAdjoint e) (i : I) : F.proj i*e=F.proj i := by simpa only [star_mul,(F.projection i).isSelfAdjoint.star_eq,eP.star_eq] using congrArg star (F.left i)
lemma field_sa (f : I → ℝ) : IsSelfAdjoint (F.field f) := isSelfAdjoint_sum _ (fun i _=>(IsSelfAdjoint.all (f i)).smul (F.projection i).isSelfAdjoint)
lemma field_proj (f : I → ℝ) (i : I) : F.field f*F.proj i=f i • F.proj i := by
  rw [field,sum_mul,sum_eq_single i]
  · rw [smul_mul_assoc,(F.projection i).isIdempotentElem.eq]
  · intro j _ ne; rw [smul_mul_assoc,F.orth ne,smul_zero]
  · simp
lemma expand_on (b : A) (fix : b*e=b) (f : I → ℝ) (eig : ∀ i,b*F.proj i=f i • F.proj i) : b=F.field f := by
  calc _ = b*(∑ i,F.proj i) := by rw [F.total,fix]
       _ = _ := by rw [mul_sum]; exact sum_congr rfl (fun i _=>eig i)
lemma field_zero : F.field (fun _=>0)=0 := by simp [field]
end SynchronousBinary.Six.Flow.CornerPVM

namespace SynchronousBinary.Six.Path
open Flow Finset Front
open scoped CStarAlgebra ComplexOrder Classical
variable {A : Type*} [CStarAlgebra A] {e : A}

/-- Site-local finite spectral data. Label types may differ at different sites. -/
structure SiteData (e : A) where
  Label : Type
  [finite : Fintype Label]
  pvm : CornerPVM e Label
  x : Label → ℝ
  bit : Label → ℝ
  lower : ∀ j,0<x j
  upper : ∀ j,x j≤1

attribute [instance] SiteData.finite
namespace SiteData
variable (s : SiteData e)
def keep := e-s.pvm.field s.bit
def potential (a b c : ℝ) := s.pvm.field (fun j=>a+b*s.x j+c/(s.x j))
def weight (d : ℝ) := s.pvm.field (fun j=>(1-(s.x j)^2)/(s.x j)*Real.sqrt (1-(d/(s.x j))^2))
end SiteData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}

/-- Scalar readout, also valid at x=1 where the open path starts. -/
lemma coeff_columns (G : Geometry M σ γ r d α) (d0 : 0<d) (d1 : d≤1) (n : ℕ) (cd : Commute (G.orbit n) G.D) (s : SiteData G.m₀.root)
    (level : G.atRoot n G.D=s.pvm.field s.x) (a b c : ℝ) :
    G.atRoot n (a • G.S.E+b • G.D+c • G.di)=s.potential a b c ∧
    G.atRoot n (CFC.sqrt (G.S.E-G.D^2)*G.di*G.w₀)=s.weight d := by
  let w := G.column n; let e := G.m₀.root; let P := s.pvm.proj; let E := G.S.E
  have we : w*e=w := (G.column_spec n).2.1; have ew : E*w=w := (G.column_spec n).1
  have fin : w*star w=G.orbit n := (G.column_spec n).2.2.2
  have id : star w*w=e := (G.column_spec n).2.2.1
  have Dx : G.D*w=w*s.pvm.field s.x := by rw [←level]; change G.D*w=w*(star w*G.D*w); rw [←mul_assoc,←mul_assoc,fin,cd.eq,mul_assoc,show G.orbit n*w=w from G.column_fixed n]
  have spec (z : M.toStarSubalgebra) (f : s.Label → ℝ) (vals : ∀ i,z*(w*P i)=f i • (w*P i)) : G.atRoot n z=s.pvm.field f := by
    apply s.pvm.expand_on _ (G.atRoot_support n z).right _; intro i
    change (star w*z*w)*P i=_; rw [mul_assoc, mul_assoc (star w),vals,mul_smul_comm,←mul_assoc,id,s.pvm.left]
  have bounds : d • (1:M.toStarSubalgebra)≤G.D+(1-E) := by
    calc _ = d • E+d • (1-E) := by rw [←smul_add,add_sub_cancel]
         _ ≤ _ := add_le_add G.dl (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 G.S.eP.one_sub.nonneg)
  have eval (i : s.Label) : let v := w*P i; let x := s.x i
      E*v=v ∧ G.D*v=x • v ∧ G.di*v=x⁻¹ • v ∧ CFC.sqrt (E-G.D^2)*v=Real.sqrt (1-x^2) • v ∧
      G.w₀*v=Real.sqrt ((1-x^2)*(1-(d/x)^2)) • v := by
    let v := w*P i; let x := s.x i
    have eu : E*v=v := by change E*(w*P i)=_; rw [←mul_assoc,ew]
    have xu : G.D*v=x • v := by change G.D*(w*s.pvm.proj i)=_; rw [←mul_assoc,Dx,mul_assoc,s.pvm.field_proj,mul_smul_comm]
    refine ⟨eu,xu,inverse_column (G.dInv d0 d1) (s.lower i).ne' eu xu,?_,?_⟩
    · apply sqrt_column _ _ (edge_square_nonneg G.S.eP G.dr.left G.dp G.du); rw [sub_mul,eu,pow_two,mul_assoc,xu,mul_smul_comm,xu,smul_smul,sub_smul,one_smul,sq]
    · apply edge_column _ _ (G.dp.isSelfAdjoint.add G.S.eP.one_sub.isSelfAdjoint) d x d0 bounds; change (G.D+(1-E))*v=_; rw [add_mul,sub_mul,one_mul,xu,eu,sub_self,add_zero]
  constructor
  · apply spec; intro i; obtain ⟨er,dr,di,_,_⟩ := eval i
    change (a • E+b • G.D+c • G.di)*(w*P i)=_; simp only [add_mul,smul_mul_assoc,er,dr,di,smul_smul,div_eq_mul_inv,add_smul]
  · apply spec; intro i; obtain ⟨_,_,di,sqv,ed⟩ := eval i
    let x := s.x i; have nn : 0≤1-x^2 := sub_nonneg.mpr (pow_le_one₀ (s.lower i).le (s.upper i))
    change (CFC.sqrt (E-G.D^2)*G.di*G.w₀)*(w*P i)=_; rw [mul_assoc,mul_assoc,ed]; simp only [mul_smul_comm,di,sqv,smul_smul]
    apply congrArg (· • (w*P i)); change Real.sqrt ((1-x^2)*_)*x⁻¹*Real.sqrt (1-x^2)=_
    rw [Real.sqrt_mul nn]; have root := Real.sq_sqrt nn; dsimp only [SiteData.weight,x] at *; simp only [div_eq_mul_inv] at *; linear_combination (s.x i)⁻¹*Real.sqrt (1-(d*(s.x i)⁻¹)^2)*root
end SynchronousBinary.Six.Path
