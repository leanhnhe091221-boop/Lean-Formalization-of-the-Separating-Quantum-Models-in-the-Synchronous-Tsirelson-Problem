import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.ResponseCayley
import SynchronousBinary.Tsirelson.ContrastPhysical
import Mathlib.Analysis.Matrix.Normed

/-! Direct analytic real section of the equal-weight physical sum. On
real scalar matrices the trace is invariant under rotations. The inverse
function theorem can therefore be applied to a map extended by the
identity on the complementary directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response Filter Topology
open scoped Matrix.Norms.Frobenius
open Band (sPhys bPhys)
variable {n : ℕ}

private def rT (n : ℕ) (i : Fin 4) : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n :=
  Complex.reLm.mapMatrix.comp
    ((((ofWeights (Rigid.caseII n)).T i).restrictScalars ℝ).comp cplx.toLinearMap)

private lemma rT_apply (i : Fin 4) (X : Rigid.Mat n) :
    rT n i X = (((ofWeights (Rigid.caseII n)).T i) (cplx X)).map Complex.re := rfl

private lemma rT_skew (i : Fin 4) (X : Rigid.Mat n) (hs : Xᵀ = X) :
    (rT n i X)ᵀ = -rT n i X := by
  have h := (ofWeights (Rigid.caseII n)).star_T i (cplx X)
  rw [(cplx_self X hs).star_eq] at h
  have hh := congrArg Neg.neg h
  rw [neg_neg] at hh
  ext j k
  have he := congrFun (congrFun hh.symm j) k
  rw [star_eq_conjTranspose,conjTranspose_apply,neg_apply] at he
  simpa [rT_apply] using congrArg Complex.re he

private lemma rT_lift (X : Rigid.Mat n) (ht : X.trace = 0) :
    ∑ i, bracket (rT n i X) (sPhys n i) = X := by
  let p := ofWeights (Rigid.caseII n)
  have hp (i : Fin 4) : p.w i = 1 := by fin_cases i <;> rfl
  have he : E (cplx X) = 0 := by rw [E_apply,cplx_trace,ht,Complex.ofReal_zero,zero_div,zero_smul]
  have heq := p.lift (cplx X)
  simp only [hp,one_smul,he,sub_zero] at heq
  have h (i : Fin 4) : bracket (rT n i X) (sPhys n i) =
      Complex.reLm.mapMatrix (D (p.s i) (p.T i (cplx X))) := by
    let G := p.T i (cplx X)
    change bracket (G.map Complex.re) (sPhys n i) =
      (G * cplx (sPhys n i) - cplx (sPhys n i) * G).map Complex.re
    ext j k
    simp [bracket,cplx_apply,mul_apply]
  simp_rw [h,← map_sum,heq]
  ext j k
  change (cplx X j k).re = _
  rw [cplx_apply,Complex.ofReal_re]

private def gen (n : ℕ) (i : Fin 4) : Rigid.Mat n →L[ℝ] Rigid.Mat n :=
  ((rT n i).comp ((1/2:ℝ) • (LinearMap.id +
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap))).toContinuousLinearMap

private lemma gen_apply (i : Fin 4) (X : Rigid.Mat n) :
    gen n i X = rT n i ((1/2:ℝ) • (X+Xᵀ)) := rfl

private lemma gen_skew (i : Fin 4) (X : Rigid.Mat n) :
    star (gen n i X) = -gen n i X := by
  rw [gen_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  apply rT_skew
  rw [transpose_smul,transpose_add,transpose_transpose,add_comm]

private def project (n : ℕ) : Rigid.Mat n →L[ℝ] Rigid.Mat n :=
  (∑ i : Fin 4, ((LinearMap.mulRight ℝ (sPhys n i) -
    LinearMap.mulLeft ℝ (sPhys n i)).comp (gen n i).toLinearMap)).toContinuousLinearMap

private lemma project_apply (X : Rigid.Mat n) :
    project n X = ∑ i, bracket (gen n i X) (sPhys n i) := by
  simp [project,bracket]

private lemma project_id (X : Rigid.Mat n) (ht : X.trace = 0) (hs : Xᵀ = X) :
    project n X = X := by
  have he : (1/2:ℝ) • (X+Xᵀ) = X := by rw [hs]; module
  simp only [project_apply,gen_apply,he,rT_lift X ht]

private def start (n : ℕ) (i : Fin 4) (X : Rigid.Mat n) :=
  rotate (gen n i X) (sPhys n i)

@[simp] private lemma start_zero (i : Fin 4) : start n i 0 = sPhys n i := by
  simp [start]

private lemma start_self (i : Fin 4) (X : Rigid.Mat n) :
    (start n i X)ᵀ = start n i X := by
  have h := star_rotate (gen_skew i X) (sPhys n i)
  simpa [start,star_eq_conjTranspose,Band.sPhys_symm] using h

private lemma project_self (X : Rigid.Mat n) : (project n X)ᵀ = project n X := by
  have h (i) : (gen n i X)ᵀ = -gen n i X := by
    simpa [star_eq_conjTranspose] using gen_skew i X
  rw [project_apply,transpose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [bracket,transpose_sub,transpose_mul,transpose_mul,h,Band.sPhys_symm,
      neg_mul,mul_neg,neg_sub_neg]

private lemma project_trace (X : Rigid.Mat n) : trace (project n X) = 0 := by
  rw [project_apply,trace_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [bracket,trace_sub,trace_mul_comm,sub_self]

private lemma start_analytic (i : Fin 4) : AnalyticAt ℝ (start n i) 0 :=
  analytic_rotate ((gen n i).analyticAt 0) (by simp) analyticAt_const

private def localSum (X : Rigid.Mat n) :=
  (∑ i, (start n i X - sPhys n i)) + (X - project n X)

private lemma localSum_analytic : AnalyticAt ℝ (localSum (n := n)) 0 := by
  have h (i : Fin 4) : AnalyticAt ℝ (fun x => start n i x - sPhys n i) 0 :=
    (start_analytic i).sub analyticAt_const
  unfold localSum
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2) |>.add (h 3)).add
    (analyticAt_id.sub ((project n).analyticAt 0))

private lemma localSum_deriv :
    HasFDerivAt (localSum (n := n)) (ContinuousLinearMap.id ℝ _) 0 := by
  have hd := (localSum_analytic (n := n)).hasStrictFDerivAt.hasFDerivAt
  suffices h : fderiv ℝ (localSum (n := n)) 0 = ContinuousLinearMap.id ℝ _ from h ▸ hd
  apply ContinuousLinearMap.ext
  intro X
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const X
  have hr (i) : HasDerivAt (fun t : ℝ => start n i (t • X) - sPhys n i)
      (bracket (gen n i X) (sPhys n i)) 0 := by
    have hg : HasDerivAt (fun t : ℝ => gen n i (t • X)) (gen n i X) 0 :=
      (gen n i).hasFDerivAt.comp_hasDerivAt 0 hx
    have hb := (deriv_rotate hg (by simp) (sPhys n i)).sub_const (sPhys n i)
    simpa only [zero_smul,map_zero,twirl_zero,rotate_zero,start] using! hb
  have hp : HasDerivAt (fun t : ℝ => project n (t • X)) (project n X) 0 :=
    (project n).hasFDerivAt.comp_hasDerivAt 0 hx
  have hm := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hr i).fun_add (hx.fun_sub hp)
  rw [← project_apply,add_sub_cancel] at hm
  exact (hd.comp_hasDerivAt_of_eq 0 hx (by simp)).unique hm

theorem real_section (n : ℕ) :
    ∃ L : Fin 4 → Rigid.Mat n → Rigid.Mat n,
      (∀ i, L i 0 = sPhys n i) ∧ (∀ i, AnalyticAt ℝ (L i) 0) ∧
      ∀ᶠ X in 𝓝 (0 : Rigid.Mat n), X.trace = 0 → Xᵀ = X →
        (∀ i, (L i X)ᵀ = L i X ∧ L i X * L i X = 1) ∧
        ∑ i, L i X = bPhys n • (1 : Rigid.Mat n) + X := by
  obtain ⟨g,hg,ha,_,_,hr⟩ := inverse_zero (localSum (n := n)) (ContinuousLinearEquiv.refl ℝ _)
    localSum_analytic (by simp [localSum]) localSum_deriv
  refine ⟨fun i X => start n i (g X),fun i => by simp only [hg,start_zero],?_,?_⟩
  · intro i
    exact AnalyticAt.comp (g := start n i) (f := g) (by rw [hg]; exact start_analytic i) ha
  have hreg : ∀ᶠ X in 𝓝 (0 : Rigid.Mat n), ∀ i, Regular (gen n i (g X)) := by
    apply eventually_all.mpr
    intro i
    exact ((gen n i).continuous.continuousAt.comp ha.continuousAt).tendsto.eventually
      (by rw [Function.comp_apply,hg,map_zero]; exact regular_nhds)
  filter_upwards [hr,hreg] with X hX hR
  intro ht hs
  constructor
  · intro i
    refine ⟨start_self i _,?_⟩
    rw [start,rotate_mul (hR i),Band.sPhys_sq,rotate,mul_one,cay_inv (hR i)]
  · have htr (i) : trace (start n i (g X) - sPhys n i) = 0 := by
      rw [start,rotate_sub (hR i),bracket,trace_sub,trace_mul_comm,sub_self]
    have htg : trace (g X) = 0 := by
      have h := congrArg trace hX
      rw [localSum,trace_add,trace_sum,trace_sub,project_trace,ht] at h
      simpa only [htr,Finset.sum_const_zero,zero_add,sub_zero] using h
    have hsg : (g X)ᵀ = g X := by
      have h := congrArg Matrix.transpose hX
      rw [hs] at h
      have h := h.trans hX.symm
      simp only [localSum,transpose_add,transpose_sum,transpose_sub,start_self,Band.sPhys_symm,
        project_self] at h
      exact sub_left_inj.mp (add_left_cancel h)
    rw [localSum,project_id _ htg hsg,sub_self,add_zero,Finset.sum_sub_distrib,
      Band.sPhys_sum] at hX
    exact sub_eq_iff_eq_add'.mp hX

end SynchronousBinary.Tsirelson.Physical
