import SynchronousBinary.Six.Geometry.SixRootColumns
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Evaluation on an eigencolumn. The column need not be a projection, a
square isometry, or nonzero. This applies to spectral weights in a root corner
without having to put a C*-norm on an algebraic matrix space. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ContinuousFunctionalCalculus CStarAlgebra Topology Ring
variable {A : Type*} [CStarAlgebra A]
lemma cfc_column (x v : A) (sa : IsSelfAdjoint x) (r : ℝ) (e : x*v=r • v) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ x)) : cfc f x*v=f r • v := by
  by_cases z : v=0; · simp [z]
  have mem : r∈spectrum ℝ x := by
    intro unit; apply z; apply unit.mul_right_inj.mp; rw [mul_zero,sub_mul,e,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,sub_self]
  let s := spectrum ℝ x; let a : s := ⟨r,mem⟩
  have eval (g : C(s,ℝ)) : cfcHom sa g*v=g a • v := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const c => change cfcHom sa (algebraMap ℝ _ c)*v=c • v; rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    | id => rw [cfcHom_id]; exact e
    | star_id => rw [map_star,cfcHom_id,sa.star_eq]; exact e
    | add p q hp hq => rw [map_add,add_mul,hp,hq,ContinuousMap.add_apply,add_smul]
    | mul p q hp hq => rw [map_mul,mul_assoc,hq,mul_smul_comm,hp,smul_smul,ContinuousMap.mul_apply,mul_comm]
    | frequently g hg =>
      have ev : Continuous (fun g : C(s,ℝ)=>g a) := continuous_eval_const a
      have rhs : Continuous (fun g : C(s,ℝ)=>g a • v) := ev.smul continuous_const
      have lhs : Continuous (fun g : C(s,ℝ)=>cfcHom sa g*v) := (cfcHom_continuous sa).mul continuous_const
      have cl : IsClosed {g : C(s,ℝ) | cfcHom sa g*v=g a • v} := isClosed_eq lhs rhs
      exact cl.mem_of_frequently_of_tendsto hg Filter.tendsto_id
  rw [cfc_apply f x sa hf]; exact eval _

variable [PartialOrder A] [StarOrderedRing A]
lemma sqrt_column (x v : A) (pos : 0≤x) (r : ℝ) (e : x*v=r • v) : CFC.sqrt x*v=Real.sqrt r • v := by
  rw [CFC.sqrt_eq_real_sqrt _ pos,cfcₙ_eq_cfc]; exact cfc_column x v pos.isSelfAdjoint r e Real.sqrt Real.continuous_sqrt.continuousOn
lemma edge_column (x v : A) (sa : IsSelfAdjoint x) (d r : ℝ) (d0 : 0<d) (lower : d • (1:A)≤x) (e : x*v=r • v) :
    edge d x*v=Real.sqrt ((1-r^2)*(1-(d/r)^2)) • v := by
  have nz (s : ℝ) (hs : s∈spectrum ℝ x) : s≠0 := (d0.trans_le ((algebraMap_le_iff_le_spectrum sa).mp (by rwa [Algebra.algebraMap_eq_smul_one]) s hs)).ne'
  apply cfc_column x v sa r e (fun t : ℝ=>Real.sqrt ((1-t^2)*(1-(d/t)^2))); fun_prop (disch := exact nz _ ‹_›)
omit [StarOrderedRing A] in
lemma inverse_column {p x i v : A} {d s : ℝ} (spec : CornerInverse p x i d) (s0 : s≠0) (P : p*v=v) (X : x*v=s • v) : i*v=s⁻¹ • v := by
  have eq := congrArg (fun t=>s⁻¹ • (i*t)) X
  simpa only [←mul_assoc,spec.inverse.2,P,mul_smul_comm,smul_smul,inv_mul_cancel₀ s0,one_smul] using eq.symm

lemma posPart_right_fixed {p z : A} (pr : IsStarProjection p) (sa : IsSelfAdjoint z) (fix : z*p=z) : z⁺*p=z⁺ := by
  have zero : z*(1-p)=0 := by rw [mul_sub,mul_one,fix,sub_self]
  have ev : z*(1-p)=(0:ℝ) • (1-p) := by rw [zero,zero_smul]
  have vp := (parts_on_eigen sa pr.one_sub 0 ev).1
  exact (sub_eq_zero.mp (by simpa only [posPart_zero,zero_smul,mul_sub,mul_one] using vp)).symm
end SynchronousBinary.Six.Front
