import SynchronousBinary.Tsirelson.ResponseDagger
import SynchronousBinary.Tsirelson.ResponseTrialContinuous
import SynchronousBinary.NormalizedHilbertSchmidt

/-! The full tangent space of four complex projections, regarded as a
real Hilbert space with the ordinary (unnormalized) trace pairing. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Full
open MatrixAnalysis Matrix Band
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ}

abbrev Tuple (d : ℕ) := Fin 4 → CMatrix d
abbrev Coords (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Complexification of a real matrix, with no change of basis. -/
def complexify : Mat d →+* CMatrix d := Complex.ofRealHom.mapMatrix

theorem complexify_smul (r : ℝ) (x : Mat d) :
    complexify (r • x) = r • complexify x := by
  ext i j
  change ((r * x i j : ℝ) : ℂ) = r • ((x i j : ℝ) : ℂ)
  rw [Complex.real_smul,Complex.ofReal_mul]

theorem complexify_trace (x : Mat d) : (trace (complexify x)).re = trace x := by
  change (∑ i, ((x i i : ℝ) : ℂ)).re = _
  rw [←Complex.ofReal_sum,Complex.ofReal_re]
  rfl

theorem complexify_symm {x : Mat d} (hx : xᵀ = x) : (complexify x)ᴴ = complexify x := by
  ext i j
  change star ((x j i : ℝ) : ℂ) = ((x i j : ℝ) : ℂ)
  rw [show x j i = x i j from congrArg (fun a : Mat d => a i j) hx]
  simp

def tangent (R : Tuple d) : Submodule ℝ (Tuple d) where
  carrier := {w | ∀ i, (w i)ᴴ = w i ∧ R i * w i + w i * R i = w i}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i
    simp only [Pi.add_apply,conjTranspose_add,(hu i).1,(hv i).1,mul_add,add_mul,
      add_add_add_comm (R i * u i) (R i * v i),(hu i).2,(hv i).2,and_self]
  smul_mem' := by
    intro c u hu i
    simp only [Pi.smul_apply,conjTranspose_smul,star_trivial,(hu i).1,mul_smul_comm,
      smul_mul_assoc,←smul_add,(hu i).2,and_self]

def Tangent (R : Tuple d) := ↥(tangent R)

variable {R : Tuple d}
instance : AddCommGroup (Tangent R) := inferInstanceAs (AddCommGroup ↥(tangent R))
instance : Module ℝ (Tangent R) := inferInstanceAs (Module ℝ ↥(tangent R))
instance : FiniteDimensional ℝ (Tangent R) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(tangent R))

def val : Tangent R →ₗ[ℝ] Tuple d := (tangent R).subtype

theorem val_mem (x : Tangent R) (i : Fin 4) :
    (val x i)ᴴ = val x i ∧ R i * val x i + val x i * R i = val x i :=
  (show ↥(tangent R) from x).property i

theorem val_inj : Function.Injective (val (R:=R)) := (tangent R).subtype_injective

lemma trace_positive (x : Tangent R) (i : Fin 4) :
    0 ≤ (trace (val x i * val x i)).re := by
  have h := trace_gram_re (val x i)
  rw [(val_mem x i).1] at h
  rw [h]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma trace_definite (x : Tangent R)
    (h : ∑ i, (trace (val x i * val x i)).re = 0) : x = 0 := by
  apply val_inj
  rw [map_zero]
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => trace_positive x i)).mp h i
    (Finset.mem_univ i)
  have ht := trace_gram_re (val x i)
  rw [(val_mem x i).1,he] at ht
  have hu := trace_gram (val x i)
  rw [←ht,Complex.ofReal_zero] at hu
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp hu

@[instance_reducible] def tangentCore (R : Tuple d) : InnerProductSpace.Core ℝ (Tangent R) where
  inner x y := ∑ i, (trace (val x i * val y i)).re
  conj_inner_symm x y := by
    simp only [starRingEnd_apply,star_trivial]
    exact Finset.sum_congr rfl fun _ _ => congrArg Complex.re (trace_mul_comm _ _)
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ => trace_positive x i
  add_left x y z := by
    simp only [map_add,Pi.add_apply,add_mul,trace_add,Complex.add_re,Finset.sum_add_distrib]
  smul_left x y c := by
    simp only [map_smul,Pi.smul_apply,smul_mul_assoc,trace_smul,Complex.smul_re,
      smul_eq_mul,starRingEnd_apply,star_trivial,Finset.mul_sum]
  definite x hx := trace_definite x hx

instance : NormedAddCommGroup (Tangent R) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := tangentCore R)

instance : InnerProductSpace ℝ (Tangent R) :=
  letI := tangentCore R
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Tangent R))

theorem tangent_inner (x y : Tangent R) :
    ⟪x,y⟫ = ∑ i, (trace (val x i * val y i)).re := rfl

end SynchronousBinary.Tsirelson.Response.Full
