import SynchronousBinary.Tsirelson.ResponseTangentAlgebra

/-! The linearized critical point equation used to amplify the Hessian
calculation in (12.6). Exact sum coordinates identify its second variation
with the projected physical response. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d n : ℕ}

theorem differentiated_tangent {S T : ℝ → Mat d} {v u : Mat d}
    (hs : HasDerivAt S v 0) (ht : HasDerivAt T u 0)
    (he : ∀ᶠ r in 𝓝 0, S r * T r + T r * S r = 0) :
    S 0 * u + u * S 0 + (v * T 0 + T 0 * v) = 0 := by
  have hd := (hs.fun_mul ht).fun_add (ht.fun_mul hs)
  have hn := hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  rw [←hn]
  abel

theorem differentiated_pair {A T : Fin 4 → ℝ → Mat d} {B U : Fin 4 → Mat d}
    (ha : ∀ i, HasDerivAt (A i) (B i) 0) (ht : ∀ i, HasDerivAt (T i) (U i) 0)
    (he : ∀ᶠ r in 𝓝 0, ∑ i, trace (A i r * T i r) = 0) :
    ∑ i, trace (B i * T i 0 + A i 0 * U i) = 0 := by
  let tr := (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  have hd (i : Fin 4) : HasDerivAt (fun r => trace (A i r * T i r))
      (trace (B i * T i 0 + A i 0 * U i)) 0 :=
    tr.hasFDerivAt.comp_hasDerivAt 0 ((ha i).fun_mul (ht i))
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem analytic_score_at (L : Fin 4 → V d → Mat d) (c : Edges)
    (x : V d) (ha : ∀ i, AnalyticAt ℝ (L i) x) :
    AnalyticAt ℝ (score c L) x := by
  have h (i j) : AnalyticAt ℝ (fun y => c i j * trace (L i y * L j y)) x :=
    analyticAt_const.mul (AnalyticAt.comp
      (g := (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap)
      (f := L i * L j) (ContinuousLinearMap.analyticAt _ _) ((ha i).mul (ha j)))
  exact (((((h 0 1).add (h 0 2)).add (h 0 3)).add (h 1 2)).add (h 1 3)).add (h 2 3)

theorem slice_first (L : Fin 4 → V d → Mat d) (b : ℝ) (c : Edges)
    (hc : ∀ i j, c i j = c j i) (x u : V d) (ha : ∀ i, DifferentiableAt ℝ (L i) x)
    (he : ∀ᶠ y in 𝓝 x, SliceEq L b y) :
    (∑ i, trace ((field c (fun j => L j x) i - (grad (score c L) x).val) *
      fderiv ℝ (L i) x u)) = 0 := by
  obtain ⟨ht,hs⟩ := tangent_derivative L b x u ha he
  have hq := score_pairing L c hc x u ha (fun i => (ht i).2)
  simp only [sub_mul,trace_sub,Finset.sum_sub_distrib,←hq]
  rw [←trace_sum,←Finset.mul_sum,hs,←dual_apply,grad,ContinuousLinearEquiv.apply_symm_apply,
    sub_self]

private theorem deriv_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : ℝ → E →L[ℝ] F} {W : E →L[ℝ] F}
    (h : HasDerivAt Y W 0) (x : E) : HasDerivAt (fun t => Y t x) (W x) 0 :=
  (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt _ h

theorem second_slice (L : Fin 4 → V d → Mat d) (b : ℝ) (c : Edges)
    (hc : ∀ i j, c i j = c j i)
    (x v g : V d) (ha : ∀ i, AnalyticAt ℝ (L i) x)
    (he : ∀ᶠ y in 𝓝 x, SliceEq L b y)
    (hx : x + grad (score c L) x = 0) (hg : v + hess (score c L) x v = g)
    (hcomm : ∀ i, Commute (x.val + field c (fun j => L j x) i) (L i x)) (u : V d) :
    let S := fun i => L i x
    let W := fun i => fderiv ℝ (L i) x v
    ∑ i, trace (second c x v g S W i * fderiv ℝ (L i) x u) = 0 := by
  let p := fun t : ℝ => x + t • v
  have h0 : p 0 = x := by simp [p]
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hh : Tendsto p (𝓝 0) (𝓝 x) := by simpa only [h0] using! hp.continuousAt.tendsto
  have hf : ∀ᶠ t in 𝓝 0, ∀ i, DifferentiableAt ℝ (L i) (p t) :=
    eventually_all.mpr fun i =>
      (hh.eventually (ha i).eventually_analyticAt).mono fun _ h => h.differentiableAt
  let S := fun i t => L i (p t)
  let W := fun i => fderiv ℝ (L i) x v
  have dS (i : Fin 4) : HasDerivAt (S i) (W i) 0 :=
    (ha i).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hp h0.symm
  let T := fun i t => fderiv ℝ (L i) (p t) u
  let U := fun i => fderiv ℝ (fderiv ℝ (L i)) x v u
  have dT (i : Fin 4) : HasDerivAt (T i) (U i) 0 :=
    deriv_eval ((ha i).fderiv.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hp h0.symm) u
  let A := fun i t => field c (fun j => S j t) i - (grad (score c L) (p t)).val
  let B := fun i => v.val + field c W i - g.val
  have dA (i : Fin 4) : HasDerivAt (A i) (B i) 0 := by
    have h₁ : HasDerivAt (fun t => field c (fun j => S j t) i) (field c W i) 0 := by
      unfold field
      exact HasDerivAt.fun_sum (fun j _ => (dS j).const_smul (c i j))
    have h₂ : HasDerivAt (fun t => (grad (score c L) (p t)).val)
        (hess (score c L) x v).val 0 :=
      (space d).subtypeL.hasFDerivAt.comp_hasDerivAt _
        ((analytic_grad (analytic_score_at L c x ha)).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq
          _ hp h0.symm)
    convert! h₁.fun_sub h₂ using 1
    unfold B
    rw [←hg,Submodule.coe_add]
    abel
  have hh' := hh.eventually he.eventually_nhds
  have hsum : ∀ᶠ t in 𝓝 0, ∑ i, trace (A i t * T i t) = 0 := by
    filter_upwards [hf,hh'] with t hd h
    exact slice_first L b c hc (p t) u hd h
  have dsum := differentiated_pair dA dT hsum
  have ht (i : Fin 4) : ∀ᶠ r in 𝓝 0, S i r * T i r + T i r * S i r = 0 := by
    filter_upwards [hf,hh'] with t hd h
    exact ((tangent_derivative L b (p t) u hd h).1 i).2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) dsum
  have hu := differentiated_tangent (dS i) (dT i) (ht i)
  have hS : S i 0 = L i x := by simp [S,h0]
  have hT : T i 0 = fderiv ℝ (L i) x u := by simp [T,h0]
  have hA : A i 0 = x.val + field c (fun j => L j x) i := by
    simp only [A,S,h0,eq_neg_of_add_eq_zero_right hx,Submodule.coe_neg]
    abel
  rw [hS,hT] at hu
  rw [hT,hA]
  exact adjust_trace (he.self_of_nhds.1 i).2 (hcomm i) hu


theorem bracket_scale (S W X T V M G : Mat d) (z : ℝ)
    (h : Commute (adjust S (X + T) W (V + M - G)) S)
    (hs : S*S = 1) (ht : S*W + W*S = 0) (ha : Commute (X + T) S) :
    bracket (V + M - G) ((1/2:ℝ) • (1 + S)) +
      bracket (z • 1 + (1/2:ℝ) • (X + T)) W = 0 := by
  have he : bracket (adjust S (X + T) W (V + M - G)) S = 0 := sub_eq_zero.mpr h.eq
  rw [adjust_bracket hs ht ha] at he
  have h₁ : ∀ A B : Mat d, bracket A ((1/2:ℝ) • (1+B)) = (1/2:ℝ) • bracket A B := by
    intro a b
    simp only [bracket,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul]
    module
  have h₂ : ∀ A B : Mat d, bracket (z • 1 + (1/2:ℝ) • A) B = (1/2:ℝ) • bracket A B := by
    intro a b
    simp only [bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    module
  rw [h₁,h₂,←smul_add,he,smul_zero]

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

/-- Linearized stationarity of the physical response lift. The multiplier
g must commute with the current sum. -/
theorem Section.linearized (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ c : Edges, (∀ i j, c i j = c j i) →
      x + grad (score c L) x = 0 →
      ∀ v g : V (2*n+1), v + hess (score c L) x v = g → Commute g.val x.val →
      ∀ (z : ℝ) (b : Fin 4 → ℝ) (i : Fin 4),
        let w := fun j => fderiv ℝ (L j) x v
        let R := projection L x
        bracket ((∑ j, w j) + (∑ j, c i j • w j) - g.val) (R i) +
        bracket ((∑ j, R j) - z • 1 + b i • 1 + (∑ j, c i j • R j)) (w i) = 0 := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [hd,h.he,h.he.eventually_nhds,stationary L h.h0 h.ha h.he,h.commute_core]
    with x ha he he' st hcomm
  intro c hc hx v g hv hg z b i
  let S := fun i => L i x
  let W := fun i => fderiv ℝ (L i) x v
  have hA (i) : Commute (x.val + field c S i) (S i) := by
    simpa [S] using! hcomm c hc 0 (by simp) (Commute.zero_left _) (by simp [hx]) i
  obtain ⟨hW,hv'⟩ := tangent_derivative L (bPhys n) x v
    (fun i => (ha i).differentiableAt) he'
  have h₂ (i) : (second c x v g S W i)ᵀ = second c x v g S W i := by
    unfold second
    refine adjust_symm (he.1 i).1 ?_ (hW i).1 ?_ (hA i)
    · simp only [S,field,transpose_add,transpose_sum,transpose_smul,symm,
        show ∀ j, (L j x)ᵀ = L j x from fun j => (he.1 j).1]
    · simp only [W,field,transpose_add,transpose_sub,transpose_sum,transpose_smul,symm,
        show ∀ j, (fderiv ℝ (L j) x v)ᵀ = fderiv ℝ (L j) x v from fun j => (hW j).1]
  have horb := second_orbit c hc x v g S W (bPhys n) (fun i => (he.1 i).2)
    (fun i => (hW i).2) he.2 hv' hg hA
  have hs := second_slice L (bPhys n) c hc x v g ha he' hx hv hA
  have hr := GlobalCritical.commute_of_stationary S _ he.1 h₂
    (st _ hs (fun K _ => horb K)) i
  let a := 2 + bPhys n/2 - z + b i + (∑ j, c i j)/2
  have heta :
      (∑ j, projection L x j) - z • 1 + b i • 1 + (∑ j, c i j • projection L x j) =
      a • 1 + (1/2:ℝ) • (x.val + field c S i) := by
    rw [projection_sum he.2,projection_field]
    unfold a S
    module
  dsimp only
  rw [heta,hv']
  exact bracket_scale (S i) (W i) x.val (field c S i) v.val (field c W i) g.val a hr
    (he.1 i).2 (hW i).2 (hA i)

end SynchronousBinary.Tsirelson.Response.Phys
