import SynchronousBinary.Tsirelson.LocalChartForm
import SynchronousBinary.Tsirelson.LocalChartFamily
import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.RestrictedUnits

/-! Tensor coordinates for the variation and normalized trace. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

structure Coords (E : Ix → Ix → V) where
  hE : Rigid.MatrixUnits (n := 2) E
  a : Aux
  q : V ≃⋆ₐ[ℂ] Big (Fin 5) a.A
  inc : a.A →⋆ₐ[ℂ] V
  hi : Function.Injective inc
  he : ∀ X i j, inc (q X i j) = units E X i j

namespace Coords
theorem exists_of_units [PartialOrder V] [StarOrderedRing V] [Nontrivial V]
    (hE : Rigid.MatrixUnits (n := 2) E) : Nonempty (Coords E) := by
  obtain ⟨A,ha,ho,hs,hn,q,ι,hi,hq⟩ := units_equiv E hE
  exact ⟨⟨hE,@Aux.mk A ha ho hs hn,q,ι,hi,hq⟩⟩

variable (d : Coords E)
def pack (s : Mat5) (b : d.a.A) : V := d.q.symm (tensor (cplx (n := 2) s) b)
def base (s : Mat5) : V := d.pack s 1
lemma pack_mul (s t : Mat5) (a b : d.a.A) :
    d.pack s a * d.pack t b = d.pack (s*t) (a*b) := by
  rw [pack,pack,pack,← map_mul,tensor_mul,map_mul]

lemma base_mul (s t : Mat5) : d.base s * d.base t = d.base (s*t) := by
  rw [base,base,pack_mul,one_mul,base]

lemma base_commute (s t : Mat5) (h : Commute s t) : Commute (d.base s) (d.base t) := by
  change _ * _ = _ * _
  rw [base_mul,base_mul,h.eq]

lemma q_base (s : Mat5) : d.q (d.base s) = tensor (cplx (n:=2) s) 1 :=
  d.q.apply_symm_apply _

lemma base_eq (s : Mat5) : d.base s = Rigid.amplify (n:=2) E s := by
  apply (show Function.Injective d.q from d.q.injective)
  rw [d.q_base]
  ext i j
  apply d.hi
  rw [tensor_apply,map_smul,map_one,cplx_apply, Complex.coe_smul,d.he,units_apply]
  have hu (a : Ix) :
      E a i * Rigid.amplify (n:=2) E s * E j a = s i j • E a a := by
    simp only [Rigid.amplify,Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, d.hE.mul, ite_mul, zero_mul, smul_ite, smul_zero]
    simp
  simp only [hu,← Finset.smul_sum,d.hE.sum]

lemma base_residual (K : Moments (Fin 4)) (s : Fin 4 → Mat5) (L : Mat5) (i : Fin 4) :
    d.base (chartResidual K s L i) = (∑ j, K i j • d.base (s j)) - d.base L := by
  apply (show Function.Injective d.q from d.q.injective)
  have aux (r : ℝ) (X : V) : d.q (r • X) = r • d.q X :=
    Rigid.map_real d.q.toStarAlgHom r X
  simp only [d.q_base,chartResidual,map_sub,map_sum,map_smul,tensor_sub,tensor_sum,
    tensor_smul,aux]


lemma e_iff (X : V) :
    amplify Physical.E (d.q X) = 0 ↔ (∑ i, units E X i i) = 0 := by
  have he : (∑ i, units E X i i) = d.inc (∑ i, d.q X i i) := by
    simp only [map_sum,d.he]
  have ht (φ : d.a.A →ₗ[ℂ] ℂ) :
      (slice φ (d.q X)).trace = φ (∑ i, d.q X i i) := by
    rw [map_sum]
    rfl
  rw [he, ← map_zero d.inc, d.hi.eq_iff]
  constructor
  · intro h
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have h₁ := congrArg (slice φ) h
    rw [slice_amplify, E_apply, map_zero, ht] at h₁
    have h₂ := congrFun (congrFun h₁ 0) 0
    simpa [smul_eq_mul] using h₂
  · intro h
    apply slice_ext
    intro φ
    rw [slice_amplify, E_apply, ht, h, map_zero, zero_div, zero_smul, map_zero]

lemma base_bound (s : Mat5) : ‖d.base s‖ ≤ ∑ i, ∑ j, |s i j| := by
  rw [base_eq, Rigid.amplify]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (d.hE.norm_le i j)


variable [PartialOrder V] (θ : V →ₚ[ℂ] ℂ) (cyc : ∀ X Y, θ (X*Y) = θ (Y*X))
include cyc

lemma trace_eq (X : V) : (θ X).re = (∑ i, (θ (d.inc (d.q X i i))).re) / 5 := by
  have h := units_trace E d.hE θ cyc X 1
  simp only [law, pow_one] at h
  simp only [d.he,h]
  ring

lemma trace_pack (s : Mat5) (a : d.a.A) :
    (θ (d.pack s a)).re = (s.trace * (θ (d.inc a)).re) / 5 := by
  rw [d.trace_eq θ cyc]
  simp only [pack, StarAlgEquiv.apply_symm_apply, tensor_apply, cplx_apply, map_smul,
    smul_eq_mul,Complex.re_ofReal_mul,Matrix.trace,Matrix.diag_apply,Finset.sum_mul]

lemma trace_base (s : Mat5) (hθ : θ 1 = 1) : (θ (d.base s)).re = s.trace / 5 := by
  rw [base, d.trace_pack θ cyc,map_one,hθ,Complex.one_re,mul_one]

lemma base_value (s : Fin 4 → Mat5) (K : Moments (Fin 4)) (hθ : θ 1 = 1) :
    objective K θ (fun i => d.base (s i)) =
      (∑ i, ∑ j, K i j * ((s i*s j).trace/5))/2 := by
  simp only [objective,d.base_mul,fun s => d.trace_base θ cyc s hθ]

lemma slope_eq (p : Rank) (κ : Ix → ℝ) (X : V) :
    (θ (d.base (Matrix.diagonal (fun i => κ (p i))) * X)).re = slope p κ θ (units E X) := by
  rw [d.trace_eq θ cyc, slope,energy]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, d.q_base,CStarMatrix.mul_apply]
  simp only [tensor_apply,cplx_apply, Matrix.diagonal_apply, apply_ite Complex.ofReal, Complex.ofReal_zero,
    ite_smul,zero_smul,ite_mul,zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    smul_mul_assoc, one_mul,map_smul,d.he,smul_eq_mul,Complex.re_ofReal_mul]
end Coords
end SynchronousBinary.Tsirelson.Dual.Clusters
