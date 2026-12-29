import SynchronousBinary.Tsirelson.ResponseMoment
import SynchronousBinary.Tsirelson.ResponseSpan
import SynchronousBinary.Tsirelson.ResponseLiftHessian
import SynchronousBinary.Tsirelson.ResponseAnchor
import SynchronousBinary.Tsirelson.ContrastSection
import SynchronousBinary.Tsirelson.GlobalCriticalStationary

/-! Full physical stationarity in Lemma 12.2, including a spectral
perturbation of the sum. These identities are exact for each anchor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d n : ℕ}

def field (c : Edges) (S : Fin 4 → Mat d) (i : Fin 4) : Mat d :=
  ∑ j, c i j • S j

theorem project_pair (X : Mat d) (v : V d) :
    dual d (project d X) v = trace (X * v.val) := by
  have ht : trace (Xᵀ * v.val) = trace (X * v.val) := by
    rw [←trace_transpose,transpose_mul,transpose_transpose,symm,trace_mul_comm]
  rw [dual_apply]
  change trace (((1/2:ℝ) • (X + Xᵀ) - (X.trace / d) • 1) * v.val) = _
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,add_mul,trace_sub,trace_smul,trace_smul,
    trace_add,ht,traceless,smul_zero,smul_eq_mul]
  ring

theorem trace_zero_tangent {s v : Mat d} (ht : s*v+v*s = 0) : trace (s*v) = 0 := by
  have he := congrArg trace ht
  rw [trace_add,trace_mul_comm v s,trace_zero] at he
  linarith

theorem score_pairing (L : Fin 4 → V d → Mat d) (c : Edges)
    (hc : ∀ i j, c i j = c j i) (x v : V d) (ha : ∀ i, DifferentiableAt ℝ (L i) x)
    (ht : ∀ i, L i x * fderiv ℝ (L i) x v + fderiv ℝ (L i) x v * L i x = 0) :
    fderiv ℝ (score c L) x v =
      ∑ i, trace (field c (fun j => L j x) i * fderiv ℝ (L i) x v) := by
  let W := fun i => fderiv ℝ (L i) x v
  let Q := fun i j y => c i j * trace (L i y * L j y)
  let tr := (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  have hd (i j : Fin 4) : HasFDerivAt (Q i j)
      (c i j • tr.comp
        (fderiv ℝ (fun y => L i y * L j y) x)) x := by
    have h₁ := ((ha i).mul (ha j)).hasFDerivAt
    exact (tr.hasFDerivAt.comp x h₁).const_smul (c i j)
  have hi (i j) : fderiv ℝ (fun y => L i y * L j y) x v =
      L i x * W j + W i * L j x := by
    change fderiv ℝ (L i * L j) x v = _
    rw [((ha i).hasFDerivAt.mul' (ha j).hasFDerivAt).fderiv]
    rfl
  have h := (((((hd 0 1).add (hd 0 2)).add (hd 0 3)).add (hd 1 2)).add (hd 1 3)).add (hd 2 3)
  change fderiv ℝ (Q 0 1 + Q 0 2 + Q 0 3 + Q 1 2 + Q 1 3 + Q 2 3) x v = _
  rw [h.fderiv]
  have ht' (i) : trace (L i x * W i) = 0 := trace_zero_tangent (ht i)
  have tr' (u : Mat d) : tr u = trace u := rfl
  have hw (i) : fderiv ℝ (L i) x v = W i := rfl
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,hi,tr',trace_add,
    field,Fin.sum_univ_four,add_mul,smul_mul_assoc,trace_smul,smul_eq_mul,
    hw,trace_mul_comm (W _) (L _ x),ht',hc 1 0,hc 2 0,hc 2 1,hc 3 0,hc 3 1,hc 3 2]
  ring

theorem field_orbit (c : Edges) (hc : ∀ i j, c i j = c j i)
    (S : Fin 4 → Mat d) (g : Mat d) :
    ∑ i, trace (field c S i * bracket g (S i)) = 0 := by
  let q := fun i j => c i j * trace (S j * bracket g (S i))
  have tr (a b e : Mat d) : trace (a * bracket b e) = trace (bracket e a * b) :=
    trace_bracket (traceLinearMap (Fin d) ℝ ℝ) trace_mul_comm a b e
  have e : ∀ i j, q i j = - q j i := by
    intro i j
    unfold q
    rw [hc i j,tr,tr,bracket_flip (S i),neg_mul,trace_neg,mul_neg]
  have hz : ∑ i, ∑ j, q i j = - ∑ i, ∑ j, q i j := by
    conv_rhs => arg 1; rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => e j i
  have ht : ∑ i, ∑ j, q i j = 0 := by linarith
  simpa only [field,Finset.sum_mul,smul_mul_assoc,trace_sum,trace_smul,smul_eq_mul]
    using! (show ∑ i, ∑ j, c i j * trace (S j * bracket g (S i)) = 0 from ht)


theorem total_orbit (c : Edges) (hc : ∀ i j, c i j = c j i)
    (S : Fin 4 → Mat d) (Y : Mat d) (hY : Commute Y (∑ i, S i)) (g : Mat d) :
    (∑ i, trace ((Y + field c S i)*bracket g (S i))) = 0 := by
  have he : (∑ i, bracket g (S i)) = bracket g (∑ i, S i) := by
    simp only [bracket,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  simp only [add_mul,trace_add,Finset.sum_add_distrib,field_orbit c hc,add_zero]
  rw [←trace_sum,←Finset.mul_sum,he]
  exact trace_bracket_vanish (traceLinearMap (Fin d) ℝ ℝ) trace_mul_comm _ _ _ hY.eq

theorem total_slice (L : Fin 4 → V d → Mat d) (b : ℝ) (c : Edges)
    (hc : ∀ i j, c i j = c j i) (x : V d) (ha : ∀ i, DifferentiableAt ℝ (L i) x)
    (he : ∀ᶠ y in 𝓝 x, SliceEq L b y) (G : Mat d)
    (hx : x + grad (score c L) x + (2:ℝ) • project d G = 0) (v : V d) :
    (∑ i, trace ((x.val + (2:ℝ) • G + field c (fun j => L j x) i) *
      fderiv ℝ (L i) x v)) = 0 := by
  obtain ⟨ht,hs⟩ := tangent_derivative L b x v ha he
  have hq := score_pairing L c hc x v ha (fun i => (ht i).2)
  simp only [add_mul,trace_add,Finset.sum_add_distrib,←hq]
  have hm := congrArg (fun z => dual d z v) hx
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,map_zero,_root_.zero_apply,
    grad,ContinuousLinearEquiv.apply_symm_apply,project_pair] at hm
  rw [dual_apply] at hm
  rw [←trace_sum,←trace_sum,←Finset.mul_sum,←Finset.mul_sum,hs,smul_mul_assoc,trace_smul]
  rw [add_right_comm]
  exact hm

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.commute_core (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ (c : Edges), (∀ i j, c i j = c j i) →
      ∀ G : Mat (2*n+1), Gᵀ = G → Commute G x.val →
      x + grad (score c L) x + (2:ℝ) • project _ G = 0 →
      ∀ i, Commute (x.val + (2:ℝ) • G + field c (fun j => L j x) i) (L i x) := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, DifferentiableAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt.mono fun _ a => a.differentiableAt
  filter_upwards [hd,h.he,h.he.eventually_nhds,stationary L h.h0 h.ha h.he] with x hf he he' st
  intro c hc G hG hcomm hx
  let Y := x.val + (2:ℝ) • G
  let S := fun i => L i x
  have hy : Commute Y (∑ i, S i) := by
    unfold S
    rw [he.2]
    change Y * _ = _ * Y
    unfold Y
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hcomm.eq]
    module
  refine GlobalCritical.commute_of_stationary S (fun i => Y + field c S i) he.1 ?_
    (st _ (total_slice L (bPhys n) c hc x hf he' G hx)
      (fun g _ => total_orbit c hc S Y hy g))
  intro i
  simp only [Y,S,field,transpose_add,transpose_smul,transpose_sum,
    symm,hG,show ∀ j, (L j x)ᵀ = L j x from fun j => (he.1 j).1]

def projection (L : Fin 4 → V d → Mat d) (x : V d) (i : Fin 4) :=
  (1/2:ℝ) • (1 + L i x)

theorem projection_sum {L : Fin 4 → V d → Mat d} {x : V d} {b : ℝ}
    (he : ∑ i, L i x = b • 1 + x.val) :
    ∑ i, projection L x i = (2 + b/2) • (1 : Mat d) + (1/2:ℝ) • x.val := by
  simp only [projection,←Finset.smul_sum,Finset.sum_add_distrib,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin]
  module

theorem projection_field (L : Fin 4 → V d → Mat d) (x : V d) (c : Edges) (i : Fin 4) :
    ∑ j, c i j • projection L x j = ((∑ j, c i j)/2) • (1 : Mat d) +
      (1/2:ℝ) • field c (fun j => L j x) i := by
  have h (j : Fin 4) : c i j • projection L x j =
      (1/2:ℝ) • (c i j • (1 : Mat d) + c i j • L j x) := by
    rw [projection,smul_comm,smul_add (c i j)]
  simp only [h,←Finset.smul_sum,Finset.sum_add_distrib,←Finset.sum_smul,field]
  module

theorem Section.commute_at_anchor (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ (c : Edges), (∀ i j, c i j = c j i) →
      ∀ G : Mat (2*n+1), Gᵀ = G → Commute G x.val →
      x + grad (score c L) x + (2:ℝ) • project _ G = 0 →
      ∀ (z : ℝ) (b : Fin 4 → ℝ) (i : Fin 4),
        Commute ((∑ j, projection L x j) - z • 1 + b i • 1 +
          (∑ j, c i j • projection L x j) + G) (projection L x i) := by
  filter_upwards [h.commute_core,h.he] with x h' he
  intro c hc G hG hg hx z b i
  let Y := x.val + (2:ℝ) • G + field c (fun j => L j x) i
  have hm : Commute Y (L i x) := h' c hc G hG hg hx i
  rw [projection_sum he.2,projection_field]
  have ea : (2 + bPhys n/2) • (1 : Mat (2*n+1)) + (1/2:ℝ) • x.val -
      z • 1 + b i • 1 +
      (((∑ j, c i j)/2) • 1 + (1/2:ℝ) • field c (fun j => L j x) i) + G =
      (2 + bPhys n/2 - z + b i + (∑ j, c i j)/2) • 1 + (1/2:ℝ) • Y := by
    unfold Y
    module
  rw [ea,projection]
  exact ((Commute.one_left _).smul_left _).add_left
    (((Commute.one_right Y).add_right hm).smul_right _ |>.smul_left _)

end SynchronousBinary.Tsirelson.Response.Phys
