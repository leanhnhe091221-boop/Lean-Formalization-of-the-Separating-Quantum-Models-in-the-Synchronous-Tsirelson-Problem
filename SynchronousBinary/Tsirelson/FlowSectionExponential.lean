import SynchronousBinary.Tsirelson.FlowSectionVaryingChart
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exponential version of the simultaneous orbit chart of Lemma 7.2.
The generator lies in the kernel of the partial trace. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞


open NormedSpace

theorem E_orbit (y : Fin 4 → Z∞) : F.E (F.orbit y) = 0 := by
  apply lp.ext
  funext j
  rw [E_apply, F.orbit_ev, Frame.orbit_apply]
  change _ = (0 : A j)
  simp only [map_neg,map_sum,map_smul,Frame.E_U,smul_zero,Finset.sum_const_zero,neg_zero]

variable [∀ j, CompleteSpace (A j)] (L : Fin 4 → lp A ∞ → lp A ∞)

def expTube (y : Fin 4 → Z∞) (i : Fin 4) :=
  exp (F.orbit y) * L i (F.coord y) * exp (-F.orbit y) - F.s i + (y i - F.proj i y)

omit [∀ j, CompleteSpace (A j)] in
theorem expTube_zero (h0 : ∀ i, L i 0 = F.s i) : F.expTube L 0 = 0 := by
  funext i
  simp [expTube,h0]

theorem analytic_expTube (ha : ∀ i, AnalyticAt ℝ (L i) 0) :
    AnalyticAt ℝ (F.expTube L) 0 := by
  unfold expTube
  apply AnalyticAt.pi
  intro i
  have hc : AnalyticAt ℝ (fun y => L i (F.coord y)) 0 :=
    AnalyticAt.comp (g := L i) (f := ⇑F.coord) (by rw [map_zero]; exact ha i)
      (F.coord.analyticAt _)
  have he : AnalyticAt ℝ (fun y => exp (F.orbit y)) 0 :=
    (exp_analytic _).comp (F.orbit.analyticAt 0)
  have hn : AnalyticAt ℝ (fun y => exp (-F.orbit y)) 0 :=
    (exp_analytic _).comp (F.orbit.analyticAt 0).neg
  have hr := (he.mul hc).mul hn
  have hp : AnalyticAt ℝ (fun y : Fin 4 → Z∞ => y i) 0 :=
    (ContinuousLinearMap.proj i : (Fin 4 → Z∞) →L[ℝ] Z∞).analyticAt _
  exact (hr.sub analyticAt_const).add (hp.sub ((F.proj i).analyticAt _))

theorem deriv_expTube (ho : ∀ j, (F.F j).OrbitExact)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) :
    HasFDerivAt (F.expTube L) (ContinuousLinearMap.id ℝ (Fin 4 → Z∞)) 0 := by
  have h := (F.analytic_expTube L ha).hasStrictFDerivAt.hasFDerivAt
  suffices fderiv ℝ (F.expTube L) 0 = ContinuousLinearMap.id ℝ (Fin 4 → Z∞) by rwa [this] at h
  apply ContinuousLinearMap.ext
  intro y
  have hy : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const y
  apply (h.comp_hasDerivAt_of_eq 0 hy (zero_smul ℝ y).symm).unique
  refine hasDerivAt_pi.mpr fun i => ?_
  have hc := F.coord.hasFDerivAt.comp_hasDerivAt 0 hy
  have hg := F.orbit.hasFDerivAt.comp_hasDerivAt 0 hy
  have hp := (F.proj i).hasFDerivAt.comp_hasDerivAt 0 hy
  have hx := (ha i).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hdE : HasFDerivAt exp (1 : Z∞ →L[ℝ] Z∞) 0 := hasFDerivAt_exp_zero
  have hg' := hdE.comp_hasDerivAt_of_eq 0 hg (by simp)
  have hg'' := hdE.comp_hasDerivAt_of_eq 0 hg.neg (by simp)
  have he := ((((hg'.fun_mul hx).fun_mul hg'').fun_sub (hasDerivAt_const 0 (F.s i))).fun_add
    (((hasDerivAt_pi.mp hy) i).fun_sub hp))
  convert! he using 1
  simp only [ContinuousLinearMap.id_apply,Function.comp_apply,Pi.neg_apply,zero_smul,map_zero,
    h0,exp_zero,neg_zero,one_apply_eq_self,mul_one,one_mul,sub_zero,hd i _ (F.E_coord y),
    ←F.right_apply]
  have hd' := F.orbit_decomposition ho y i
  unfold bracket at hd'
  rw [mul_neg]
  rw [←hd']
  abel

theorem expTube_inverse (ho : ∀ j, (F.F j).OrbitExact)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) :
    ∃ f : (Fin 4 → Z∞) → Fin 4 → Z∞,
      Tendsto f (𝓝 F.s) (𝓝 0) ∧ ∀ᶠ Y in 𝓝 F.s, F.expTube L (f Y) = Y - F.s := by
  obtain ⟨f,hf,hfa,_,_,hr⟩ := inverse_zero (F.expTube L) (ContinuousLinearEquiv.refl ℝ _)
    (F.analytic_expTube L ha) (F.expTube_zero L h0) (F.deriv_expTube L ho h0 ha hd)
  have ht : Tendsto (fun Y => Y - F.s) (𝓝 F.s) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun Y => Y - F.s)).tendsto F.s
  exact ⟨fun Y => f (Y - F.s), hf ▸ hfa.continuousAt.tendsto.comp ht, ht.eventually hr⟩




theorem exp_chart (ho : ∀ j, (F.F j).OrbitExact)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i))
    (he : ∀ᶠ x in 𝓝 (0:Z∞), F.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
      ∀ j, ∑ i, (F.F j).w i • L i x j = (F.F j).b • (1:A j) + x j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in 𝓝 F.s, (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
      ∃ x g : Z∞, ‖x‖ < ε ∧ ‖g‖ < ε ∧ star x = x ∧ F.E x = 0 ∧
        star g = -g ∧ F.E g = 0 ∧ ∀ i, Y i = exp g * L i x * exp (-g) := by
  let +nondep : NormedAlgebra ℚ (lp A ∞) := .restrictScalars ℚ ℝ _
  intro ε hε
  obtain ⟨f,hf,hinv⟩ := F.expTube_inverse L ho h0 ha hd
  have hx : Tendsto (F.coord ∘ f) (𝓝 F.s) (𝓝 0) := by
    simpa using (F.coord.continuous.tendsto _).comp hf
  have hg : Tendsto (F.orbit ∘ f) (𝓝 F.s) (𝓝 0) := by
    simpa using (F.orbit.continuous.tendsto _).comp hf
  let Z := fun Y i => exp (F.orbit (f Y)) * L i (F.coord (f Y)) * exp (-F.orbit (f Y))
  have ht (i : Fin 4) : Tendsto (fun Y => Z Y i) (𝓝 F.s) (𝓝 (F.s i)) := by
    simpa [h0] using! (hg.exp.mul ((ha i).continuousAt.tendsto.comp hx)).mul hg.neg.exp
  have near (i : Fin 4) : ∀ᶠ y in 𝓝 (F.s i), ‖1-F.s i*y‖ < 1 := by
    have h : Continuous (fun y => ‖1-F.s i*y‖) := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simp [F.sq_s]))
  have hn : ∀ᶠ Y in 𝓝 F.s, ∀ i, ‖1-F.s i*Y i‖ < 1 ∧ ‖1-F.s i*Z Y i‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).tendsto F.s).eventually (near i)).and
      ((ht i).eventually (near i))
  filter_upwards [hinv,hx.eventually he,hn,
    hx.norm.eventually (gt_mem_nhds (by simpa using hε)),
    hg.norm.eventually (gt_mem_nhds (by simpa using hε))]
    with Y hY hs hnear boundX boundG
  intro hsym
  simp only [Function.comp_apply] at hs
  let g := F.orbit (f Y)
  have hstar : star (exp g) = exp (-g) := by rw [star_exp,F.orbit_skew]
  obtain ⟨hu,hu'⟩ := Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (show star g = -g from F.orbit_skew _)))
  refine ⟨F.coord (f Y),g,boundX,boundG,F.coord_star _,F.E_coord _,
    F.orbit_skew _,F.E_orbit _,fun i => ?_⟩
  obtain ⟨hi,hi'⟩ := (hs (F.E_coord _) (F.coord_star _)).1 i
  have hz : star (Z Y i) = Z Y i := by
    change star (exp g * L i (F.coord (f Y)) * exp (-g)) =
      exp g * L i (F.coord (f Y)) * exp (-g)
    rw [←hstar,star_mul,star_mul,star_star,hi,mul_assoc]
  have hz' : Z Y i * Z Y i = 1 := by
    change exp g * L i (F.coord (f Y)) * exp (-g) *
      (exp g * L i (F.coord (f Y)) * exp (-g)) = 1
    rw [←hstar,←mul_assoc,←mul_assoc,mul_assoc _ (star (exp g)) (exp g),
      hu,mul_one,mul_assoc (exp g),hi',mul_one,hu']
  apply F.unique_symmetry i (hsym i).1 hz (hsym i).2 hz' (hnear i).1 (hnear i).2
  have eq : Z Y i - F.s i + (f Y i - F.proj i (f Y)) = Y i - F.s i := congrFun hY i
  have h : Y i - Z Y i = f Y i - F.proj i (f Y) := by
    calc Y i - Z Y i = (Y i - F.s i) - (Z Y i - F.s i) := by abel
         _ = _ := by rw [←eq]; abel
  rw [h,map_sub,proj_apply,tangent_idem,sub_self]

end SynchronousBinary.Tsirelson.Response.Flow.Varying
