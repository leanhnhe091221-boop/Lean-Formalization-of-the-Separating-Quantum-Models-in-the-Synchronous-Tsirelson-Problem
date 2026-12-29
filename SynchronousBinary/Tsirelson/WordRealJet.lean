import SynchronousBinary.Tsirelson.WordRotation
import SynchronousBinary.Tsirelson.WordShiftBlockMap
import SynchronousBinary.Tsirelson.FlowSectionWordGenerator
import SynchronousBinary.Tsirelson.FlowSectionRotate

/-! ## The physical derivative in real coordinates
The common infinitesimal conjugation differentiates the field by a single
commutator. Pairing this term with the trace adjoint recovers the
bilinear rotation term in (9.9). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Response Physical Shift
open scoped Matrix.Norms.L2Operator

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma derivative_conjugation (a : Parameters) (s d : Fin 4 → A) (x : A) :
    a.derivative s (fun i => d i + bracket x (s i)) =
      a.derivative s d + bracket x (a.eval s) := by
  have hs : a.sumPair (fun i => d i + bracket x (s i)) = a.sumPair d + bracket x (a.sumPair s) := by
    simp only [Parameters.sumPair,bracket,smul_add,smul_sub,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc]
    abel
  have hd (i j) : a.diffPair (fun i => d i + bracket x (s i)) i j =
      a.diffPair d i j + bracket x (a.diffPair s i j) := by
    simp only [Parameters.diffPair,bracket,smul_add,smul_sub,mul_sub,sub_mul,
      mul_smul_comm,smul_mul_assoc]
    abel
  simp only [Parameters.derivative,Parameters.eval,hs,hd]
  simp only [bracket,add_mul,mul_add,
    sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,mul_assoc,smul_add,smul_sub]
  abel

end

variable {n : ℕ}
lemma cplx_bracket (X Y : Rigid.Mat n) :
    cplx (bracket X Y) = bracket (cplx X) (cplx Y) := by
  simp only [bracket,map_sub,map_mul]

lemma cplx_field (a : Parameters) (s : Fin 4 → Rigid.Mat n) :
    a.eval (fun i => cplx (s i)) = cplx (a.eval s) := by
  simp only [Parameters.eval,Parameters.sumPair,Parameters.diffPair,map_add,map_sub,map_mul,map_smul]

lemma cplx_derivative (a : Parameters) (s d : Fin 4 → Rigid.Mat n) :
    a.derivative (fun i => cplx (s i)) (fun i => cplx (d i)) = cplx (a.derivative s d) := by
  simp only [Parameters.derivative,Parameters.sumPair,Parameters.diffPair,
    map_add,map_sub,map_mul,map_smul]

variable (w : Weights n) (T : Gen n) {p : Physical.Block (Site n)} (g : Generators p)
  (hw : ∀ i, p.w i = realW w i)
  (hs : ∀ i, p.s i = cplx (realS w i))
  (ht : ∀ i X, g.T i (cplx X) = cplx (T i X))

include hs ht in
theorem dK_decomposition (a : Parameters) (Y : Rigid.Mat n) :
    g.dK a (cplx Y) =
      cplx (a.derivative (realS w) (Z w T Y)) +
      bracket (g.correction (cplx Y)) (cplx (a.eval (realS w))) := by
  have h : (fun i => g.speed i (cplx Y)) =
      fun i => cplx (Z w T Y i) + bracket (g.correction (cplx Y)) (p.s i) := by
    funext i
    rw [Generators.speed,LinearMap.comp_apply,LinearMap.add_apply,map_add,ht,hs,Z,cplx_bracket]
    rfl
  rw [g.dK_apply,h,derivative_conjugation,funext hs,cplx_field,cplx_derivative]

include hw hs ht in
theorem correction_trace (X Y : Rigid.Mat n) :
    trace (cplx X * g.correction (cplx Y)) =
      (1/2 : ℝ) • ∑ i, realW w i •
        ((trace (T i X * Z w T Y i) : ℝ) : ℂ) := by
  rw [g.correction_apply,mul_smul_comm,trace_smul,Finset.mul_sum,Matrix.trace_sum]
  refine congrArg ((1/2:ℝ) • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hw,mul_smul_comm,trace_smul,← g.adj,ht,ht,hs,D_apply,Z,bracket,
    ← map_mul,← map_mul,← map_sub,← map_mul,cplx_trace]

include hw hs ht in
theorem dK_pair (a : Parameters) (X Y : Rigid.Mat n) :
    trace (cplx X * g.dK a (cplx Y)) =
      ((trace (X * a.derivative (realS w) (Z w T Y)) : ℝ) : ℂ) +
      (1/2 : ℝ) • ∑ i, realW w i •
        ((trace (T i (bracket (a.eval (realS w)) X) * Z w T Y i) : ℝ) : ℂ) := by
  let K := a.eval (realS w)
  have h : trace (cplx X * bracket (g.correction (cplx Y)) (cplx K)) =
      trace (cplx (bracket K X) * g.correction (cplx Y)) := by
    rw [cplx_bracket,bracket,bracket,mul_sub,sub_mul,trace_sub,trace_sub,
      ← mul_assoc,trace_mul_comm _ (cplx K),mul_assoc,mul_assoc]
  rw [dK_decomposition w T g hs ht,mul_add,trace_add,h,correction_trace w T g hw hs ht,
    ← map_mul,cplx_trace]

include hw hs ht in
theorem dK_raw (a : Parameters) (X Y : Rigid.Mat n) :
    2 * (trace (cplx X * g.dK a (cplx Y))).re = raw w T a X Y := by
  rw [dK_pair w T g hw hs ht]
  simp only [Complex.smul_re,Complex.ofReal_re,Complex.add_re,Complex.re_sum,
    smul_eq_mul,raw,rho]
  ring

include hw hs ht in
theorem dK_im (a : Parameters) (X Y : Rigid.Mat n) :
    (trace (cplx X * g.dK a (cplx Y))).im = 0 := by
  rw [dK_pair w T g hw hs ht]
  simp [Complex.im_sum]

lemma cplx_unitAt (i j : Site n) :
    cplx (unitAt i j) = (Matrix.single i j 1 : Physical.Mat (Site n)) := by
  ext k l
  simp [cplx_apply,unitAt,Matrix.single,apply_ite]

variable {I : Type}
theorem kernel_trace (V : Rigid.Mat n) (hV : Vᵀ * V = 1)
    (o : Option I ≃ Site n) (a : Parameters) (i j k l : Option I) :
    physicalKernel o ((g.rotate V hV).dK a) i j k l =
      2 * (trace (cplx (V * unitAt (o i) (o j) * Vᵀ) *
        g.dK a (cplx (V * unitAt (o k) (o l) * Vᵀ)))).re := by
  have e (X : Physical.Mat (Site n)) :
      trace (cplx (V * unitAt (o i) (o j) * Vᵀ) * X) =
      (cplx Vᵀ * X * cplx V) (o j) (o i) := by
    rw [map_mul,map_mul,cplx_unitAt,mul_assoc,mul_assoc,trace_mul_comm (cplx V),
      mul_assoc,Matrix.trace_single_mul,one_smul]
  rw [physicalKernel,g.rotate_dK,e,map_mul cplx,map_mul cplx,cplx_unitAt]

include hw hs ht in
theorem kernel_raw (V : Rigid.Mat n) (hV : Vᵀ * V = 1)
    (o : Option I ≃ Site n) (a : Parameters) (i j k l : Option I) :
    physicalKernel o ((g.rotate V hV).dK a) i j k l =
      raw w T a (V * unitAt (o i) (o j) * Vᵀ) (V * unitAt (o k) (o l) * Vᵀ) := by
  rw [kernel_trace,dK_raw w T g hw hs ht]

theorem generator_kernel_raw (V : Rigid.Mat n) (hV : Vᵀ * V = 1)
    (o : Option I ≃ Site n) (a : Parameters) (i j k l : Option I) :
    physicalKernel o (((Generator.generators w).rotate V hV).dK a) i j k l =
      raw w (Generator.T w) a (V * unitAt (o i) (o j) * Vᵀ)
        (V * unitAt (o k) (o l) * Vᵀ) :=
  kernel_raw w (Generator.T w) (Generator.generators w) (fun _ => rfl) (fun _ => rfl)
    (Generator.generators_apply w) V hV o a i j k l

theorem dK_real (V : Rigid.Mat n) (hv : Vᵀ * V = 1) (a : Parameters)
    (i j k l : Site n) :
    (((Generator.generators w).rotate V hv).dK a (Matrix.single k l 1) i j).im = 0 := by
  have h := dK_im w (Generator.T w) (Generator.generators w)
    (fun _ => rfl) (fun _ => rfl) (Generator.generators_apply w)
    a (V * unitAt j i * Vᵀ) (V * unitAt k l * Vᵀ)
  rw [map_mul cplx,map_mul cplx,cplx_unitAt,mul_assoc,mul_assoc,
    trace_mul_comm (cplx V),mul_assoc,Matrix.trace_single_mul,one_smul,
    map_mul cplx,map_mul cplx,cplx_unitAt] at h
  rw [(Generator.generators w).rotate_dK]
  exact h

end SynchronousBinary.Tsirelson.Word.Rotation
