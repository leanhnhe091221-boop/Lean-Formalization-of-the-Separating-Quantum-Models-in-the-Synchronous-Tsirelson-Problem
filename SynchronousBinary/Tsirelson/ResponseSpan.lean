import SynchronousBinary.Tsirelson.ResponsePhysical
import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.ContrastScore
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Openness of the transverse splitting for the moving physical minimum. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem surjective_near {E F G : Type*} [TopologicalSpace E] [Zero E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E → F →ₗ[ℝ] G) (h : Function.Surjective (A 0))
    (hc : ∀ y, ContinuousAt (fun x => A x y) 0) :
    ∀ᶠ x in 𝓝 (0:E), Function.Surjective (A x) := by
  obtain ⟨B,hB⟩ := (A 0).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let D : E → G →L[ℝ] G := fun x => ((A x).comp B).toContinuousLinearMap
  have hd : ContinuousAt D 0 := continuousAt_clm_apply.mpr fun y => hc (B y)
  have he : D 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    exact LinearMap.congr_fun hB y
  have hu : ∀ᶠ x in 𝓝 (0:E), IsUnit (D x) :=
    hd.eventually (Units.isOpen.mem_nhds (by rw [he]; exact isUnit_one))
  filter_upwards [hu] with x hx
  intro z
  exact ⟨B (Ring.inverse (D x) z),
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hx) z⟩

variable {d n : ℕ}

def horizontal (s : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun y := (1/4:ℝ) • ((y+yᵀ) - s*(y+yᵀ)*s)
  map_add' y z := by
    simp only [transpose_add]
    rw [add_add_add_comm y z]
    simp only [mul_add,add_mul]
    module
  map_smul' r y := by
    simp only [transpose_smul, RingHom.id_apply,←smul_add,mul_smul_comm,smul_mul_assoc,
      ←smul_sub]
    exact smul_comm _ _ _

theorem horiz_spec (s y : Mat d) (hs : sᵀ = s) (h : s*s = 1) :
    (horizontal s y)ᵀ = horizontal s y ∧
      s * horizontal s y + horizontal s y * s = 0 := by
  change ((1/4:ℝ) • ((y+yᵀ) - s*(y+yᵀ)*s))ᵀ = _ ∧ _
  constructor
  · simp only [horizontal,LinearMap.coe_mk,AddHom.coe_mk,transpose_smul,transpose_sub,
      transpose_mul,transpose_add,transpose_transpose,hs,add_comm y,mul_assoc]
  · simp only [horizontal,LinearMap.coe_mk,AddHom.coe_mk,mul_smul_comm,smul_mul_assoc,
      ← smul_add]
    have h' (z : Mat d) : s * (z - s*z*s) + (z - s*z*s)*s = 0 := by
      rw [mul_sub,sub_mul,←mul_assoc s (s*z),←mul_assoc s s,mul_assoc (s*z),h,one_mul,mul_one]
      abel
    rw [h',smul_zero]

theorem horiz_id (s y : Mat d) (h : s*s = 1) (hy : yᵀ = y) (ht : s*y+y*s = 0) :
    horizontal s y = y := by
  have e : s*y*s = -y := by
    rw [eq_neg_of_add_eq_zero_left ht,neg_mul,mul_assoc,h,mul_one]
  change (1/4:ℝ) • ((y+yᵀ) - s*(y+yᵀ)*s) = _
  rw [hy,mul_add,add_mul,e]
  module

def skew (g : Mat d) := (1/2:ℝ) • (g - gᵀ)
theorem skew_transpose (g : Mat d) : (skew g)ᵀ = -skew g := by
  simp [skew,←smul_neg]

theorem skew_fix (g : Mat d) (h : gᵀ = -g) : skew g = g := by
  rw [skew,h]; module

theorem bracket_horiz (s g : Mat d) (h : s*s = 1) (hs : sᵀ = s) (hg : gᵀ = -g) :
    horizontal s (bracket g s) = bracket g s := by
  apply horiz_id _ _ h
  · simp [bracket,hs,hg,sub_eq_add_neg,add_comm]
  · rw [bracket,mul_sub,sub_mul,←mul_assoc _ s g,mul_assoc g s,h,one_mul,mul_one,mul_assoc]
    abel


def SliceEq (L : Fin 4 → V d → Mat d) (b : ℝ) (x : V d) : Prop :=
  (∀ i, (L i x)ᵀ = L i x ∧ L i x * L i x = 1) ∧ ∑ i, L i x = b • 1 + x.val

theorem tangent_derivative (L : Fin 4 → V d → Mat d) (b : ℝ) (x v : V d)
    (ha : ∀ i, DifferentiableAt ℝ (L i) x) (he : ∀ᶠ y in 𝓝 x, SliceEq L b y) :
    let W := fun i => fderiv ℝ (L i) x v
    (∀ i, (W i)ᵀ = W i ∧ L i x * W i + W i * L i x = 0) ∧ ∑ i, W i = v.val := by
  let p := fun t : ℝ => x + t • v
  have h0 : p 0 = x := by simp [p]
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hl (i : Fin 4) : HasDerivAt (fun t => L i (p t)) (fderiv ℝ (L i) x v) 0 :=
    (ha i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hh := (show Tendsto p (𝓝 0) (𝓝 x) by simpa only [h0] using! hp.continuousAt.tendsto)
  have h := hh.eventually he
  constructor
  · intro i
    have hs : (fun t => star (L i (p t))) =ᶠ[𝓝 0] (fun t => L i (p t)) := by
      filter_upwards [h] with t ht
      rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,(ht.1 i).1]
    have hq : (fun t => L i (p t) * L i (p t)) =ᶠ[𝓝 0] (fun _ => 1) := by
      filter_upwards [h] with t ht using (ht.1 i).2
    have h₁ := (hl i).star.unique ((hl i).congr_of_eventuallyEq hs)
    have h₂ := ((hl i).fun_mul (hl i)).unique
      ((hasDerivAt_const 0 (1:Mat d)).congr_of_eventuallyEq hq)
    rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at h₁
    rw [h0,add_comm] at h₂
    exact ⟨h₁,h₂⟩
  · have hq : (fun t => ∑ i, L i (p t)) =ᶠ[𝓝 0] (fun t => b • 1 + (p t).val) := by
      filter_upwards [h] with t ht using ht.2
    have hd := (space d).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hp
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hl i)).unique
      ((hd.const_add (b • (1:Mat d))).congr_of_eventuallyEq hq)

abbrev Directions (d : ℕ) := Mat d × V d × (Fin 4 → Mat d)

def differential (L : Fin 4 → V d → Mat d) (x : V d) :
    Directions d →ₗ[ℝ] (Fin 4 → Mat d) where
  toFun z i := bracket (skew z.1) (L i x) + fderiv ℝ (L i) x z.2.1 +
    (z.2.2 i - horizontal (L i x) (z.2.2 i))
  map_add' y z := by
    funext i
    have h : skew (y.1+z.1) = skew y.1 + skew z.1 := by
      simp only [skew,transpose_add]; module
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,h,bracket,mul_add,add_mul,map_add]
    abel
  map_smul' r z := by
    funext i
    have h : skew (r • z.1) = r • skew z.1 := by
      simp only [skew,transpose_smul]; module
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,h,bracket,mul_smul_comm,
      smul_mul_assoc,map_smul,RingHom.id_apply,smul_add,smul_sub]

theorem differential_continuous (L : Fin 4 → V d → Mat d) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (z : Directions d) : ContinuousAt (fun x => differential L x z) 0 := by
  refine continuousAt_pi.mpr fun i => ?_
  simp only [differential,horizontal,LinearMap.coe_mk,AddHom.coe_mk,bracket]
  have h := (ha i).continuousAt
  have h' := (ha i).fderiv.continuousAt
  fun_prop


theorem differential_surj (L : Fin 4 → V (2*n+1) → Mat (2*n+1))
    (h0 : ∀ i, L i 0 = sPhys n i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (he : ∀ᶠ x in 𝓝 0, SliceEq L (bPhys n) x) :
    Function.Surjective (differential L 0) := by
  intro y
  let T := fun i => horizontal (sPhys n i) (y i)
  have h (i : Fin 4) := horiz_spec (sPhys n i) (y i) (sPhys_symm n i) (sPhys_sq n i)
  have tr : trace (∑ i, T i) = 0 := by
    rw [trace_sum]
    exact Finset.sum_eq_zero fun i _ =>
      Contrast.trace_tangent (sPhys_sq n i) (h i).2
  let v : V (2*n+1) := ⟨∑ i, T i, by
    constructor
    · rw [transpose_sum]
      exact Finset.sum_congr rfl fun i _ => (h i).1
    · exact tr⟩
  obtain ⟨h₁,h₂⟩ := tangent_derivative L _ 0 v (fun i => (ha i).differentiableAt) he
  let W := fun i => T i - fderiv ℝ (L i) 0 v
  have hW (i : Fin 4) : (W i)ᵀ = W i := by
    unfold W
    rw [transpose_sub,(h₁ i).1]
    exact congrArg (· - fderiv ℝ (L i) 0 v) (h i).1
  have ht (i : Fin 4) : sPhys n i * W i + W i * sPhys n i = 0 := by
    have hd := (h₁ i).2
    rw [h0] at hd
    unfold W T
    rw [mul_sub,sub_mul,sub_add_sub_comm,(h i).2,hd,sub_self]
  have hsum : ∑ i, W i = 0 := by
    unfold W
    rw [Finset.sum_sub_distrib,h₂]
    exact sub_self _
  obtain ⟨g,hg,hg'⟩ := Physical.orbit_real (Rigid.caseII n) rfl rfl rfl rfl W hW ht hsum
  refine ⟨(g,v,y),?_⟩
  funext i
  change bracket (skew g) (L i 0) + fderiv ℝ (L i) 0 v +
    (y i - horizontal (L i 0) (y i)) = y i
  rw [h0,skew_fix _ hg]
  have hwi : W i = bracket g (sPhys n i) := hg' i
  rw [←hwi]
  unfold W T
  abel

theorem span (L : Fin 4 → V (2*n+1) → Mat (2*n+1))
    (h0 : ∀ i, L i 0 = sPhys n i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (he : ∀ᶠ x in 𝓝 0, (∀ i, (L i x)ᵀ = L i x ∧ L i x * L i x = 1) ∧
      ∑ i, L i x = bPhys n • 1 + x.val) :
    ∀ᶠ x in 𝓝 0, ∀ W : Fin 4 → Mat (2*n+1),
      (∀ i, (W i)ᵀ = W i ∧ L i x * W i + W i * L i x = 0) →
      ∃ (g : Mat (2*n+1)) (v : V (2*n+1)), gᵀ = -g ∧
        ∀ i, W i = bracket g (L i x) + fderiv ℝ (L i) x v := by
  have hs := surjective_near _ (differential_surj L h0 ha he) (differential_continuous L ha)
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, DifferentiableAt ℝ (L i) x :=
    eventually_all.mpr fun i => (ha i).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hs,hd,he,he.eventually_nhds] with x sur diff spec spec'
  intro W ht
  obtain ⟨⟨g,v,y⟩,hg⟩ := sur W
  obtain ⟨hw,_⟩ := tangent_derivative L (bPhys n) x v diff spec'
  refine ⟨skew g,v,skew_transpose _,?_⟩
  intro i
  let q := horizontal (L i x)
  have e : bracket (skew g) (L i x) + fderiv ℝ (L i) x v + (y i - q (y i)) =
      W i := congrFun hg i
  have hi := congrArg q e
  have hq := horiz_spec _ (y i) (spec.1 i).1 (spec.1 i).2
  have qi := horiz_id _ (q (y i)) (spec.1 i).2 hq.1 hq.2
  unfold q at *
  rw [map_add,map_add,map_sub,qi,sub_self,add_zero,
    bracket_horiz _ _ (spec.1 i).2 (spec.1 i).1 (skew_transpose _),
    horiz_id _ (W i) (spec.1 i).2 (ht i).1 (ht i).2,
    horiz_id _ _ (spec.1 i).2 (hw i).1 (hw i).2] at hi
  exact hi.symm

theorem stationary (L : Fin 4 → V (2*n+1) → Mat (2*n+1))
    (h0 : ∀ i, L i 0 = sPhys n i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (he : ∀ᶠ x in 𝓝 0, (∀ i, (L i x)ᵀ = L i x ∧ L i x * L i x = 1) ∧
      ∑ i, L i x = bPhys n • 1 + x.val) :
    ∀ᶠ x in 𝓝 0, ∀ G : Fin 4 → Mat (2*n+1),
      (∀ v, ∑ i, trace (G i * fderiv ℝ (L i) x v) = 0) →
      (∀ g : Mat (2*n+1), gᵀ = -g → ∑ i, trace (G i * bracket g (L i x)) = 0) →
      ∀ W : Fin 4 → Mat (2*n+1),
        (∀ i, (W i)ᵀ = W i ∧ L i x * W i + W i * L i x = 0) →
        ∑ i, trace (G i * W i) = 0 := by
  filter_upwards [span L h0 ha he] with x hx
  intro G hv hg W hw
  obtain ⟨g,v,hs,e⟩ := hx W hw
  simp only [e,mul_add,trace_add,Finset.sum_add_distrib,hg g hs,hv,add_zero]

end SynchronousBinary.Tsirelson.Response.Phys
