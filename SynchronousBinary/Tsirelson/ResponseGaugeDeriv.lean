import Mathlib.Analysis.Calculus.Deriv.Prod
import SynchronousBinary.Tsirelson.ResponseMoment

/-! First jets at the origin of the maps in the gauge equation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Frame
open Filter Topology
set_option maxHeartbeats 800000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A]
variable (F : Frame A)

theorem analytic_block (i : Fin 4) : AnalyticAt ℝ (fun x => F.block x i) 0 :=
  analytic_rotate ((F.T i).analyticAt 0) (F.good_zero i) analyticAt_const

theorem analytic_mu : AnalyticAt ℝ F.mu 0 := by
  unfold mu
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (analyticAt_const (v := F.w i)).smul ((F.analytic_block i).sub analyticAt_const)

theorem analytic_B : AnalyticAt ℝ F.B 0 := by
  unfold B
  apply Finset.analyticAt_fun_sum
  intro i _
  have ht := analytic_twirl ((F.T i).analyticAt 0) (F.good_zero i)
    (analyticAt_const (v := F.s i))
  exact (analyticAt_const (v := F.w i)).smul (((F.U i).analyticAt _).comp
    (ht.sub (analyticAt_const (v := F.s i))))

theorem analytic_R (i : Fin 4) : AnalyticAt ℝ (fun z : A × A => F.R z.1 z.2 i) 0 := by
  have ha : AnalyticAt ℝ (fun z : A × A => F.T i z.1) 0 :=
    ((F.T i).comp (ContinuousLinearMap.fst ℝ A A)).analyticAt _
  exact analytic_twirl ha (F.good_zero i)
    (((F.T i).comp (ContinuousLinearMap.snd ℝ A A)).analyticAt _)


theorem analytic_dmu : AnalyticAt ℝ (fun z : A × A => F.dmu z.1 z.2) 0 := by
  unfold dmu
  apply Finset.analyticAt_fun_sum
  intro i _
  have ht : AnalyticAt ℝ (fun z : A × A => F.block z.1 i) 0 :=
    AnalyticAt.comp (g := fun x => F.block x i) (F.analytic_block i) (f := fun z : A × A => z.1) ((ContinuousLinearMap.fst ℝ A A).analyticAt 0)
  exact (analyticAt_const (v := F.w i)).smul
    (((F.analytic_R i).mul ht).sub (ht.mul (F.analytic_R i)))

theorem analytic_adjoint {Y : A × A → Fin 4 → A}
    (hY : ∀ i, AnalyticAt ℝ (fun z => Y z i) 0) :
    AnalyticAt ℝ (fun z => F.adjoint z.1 (Y z)) 0 := by
  unfold adjoint
  apply Finset.analyticAt_fun_sum
  intro i _
  have ha : AnalyticAt ℝ (fun z : A × A => F.T i z.1) 0 :=
    ((F.T i).comp (ContinuousLinearMap.fst ℝ A A)).analyticAt _
  have hr := analytic_rotate ha.neg (F.good_zero i).neg (hY i)
  have hs : AnalyticAt ℝ (fun _ : A × A => F.s i) 0 := analyticAt_const
  have ht := analytic_twirl ha (F.good_zero i) ((hr.mul hs).sub (hs.mul hr))
  exact (analyticAt_const (v := F.w i)).smul (((F.U i).analyticAt _).comp ht)

theorem analytic_C : AnalyticAt ℝ (fun z : A × A => F.C z.1 z.2) 0 :=
  F.analytic_adjoint (Y := fun z => F.R z.1 z.2) F.analytic_R

theorem analytic_D : AnalyticAt ℝ (fun z : A × A => F.D z.1 z.2) 0 :=
  F.analytic_adjoint (Y := fun z _ => z.2) (fun _ => (ContinuousLinearMap.snd ℝ A A).analyticAt 0)


omit [StarRing A] [CompleteSpace A] in
theorem jet_pair {L : A → A → A} (ha : AnalyticAt ℝ (fun z : A × A => L z.1 z.2) 0)
    (h1 : ∀ x, L x 0 = 0) (h2 : ∀ (s : ℝ) y, L 0 (s • y) = s • L 0 y)
    {x y : ℝ → A} {v w : A} (hx : HasDerivAt x v 0) (hy : HasDerivAt y w 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    HasDerivAt (fun s => L (x s) (y s)) (L 0 w) 0 := by
  let f := fun z : A × A => L z.1 z.2
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 := ha.hasStrictFDerivAt.hasFDerivAt
  have e (p : A × A) : HasDerivAt (fun s : ℝ => f (s • p)) (fderiv ℝ f 0 p) 0 :=
    hd.comp_hasDerivAt_of_eq _ (by simpa using! (hasDerivAt_id' (0:ℝ)).smul_const p)
      (zero_smul ℝ p).symm
  have e₁ := e (v,0)
  have e₂ := e (0,w)
  simp only [f,Prod.smul_fst,Prod.smul_snd,smul_zero,h1,h2] at e₁ e₂
  have e₃ : fderiv ℝ f 0 (v,0) = 0 := e₁.unique (hasDerivAt_const _ _)
  have e₄ : fderiv ℝ f 0 (0,w) = L 0 w := e₂.unique
    (by simpa using! (hasDerivAt_id' (0:ℝ)).smul_const (L 0 w))
  have he := hd.comp_hasDerivAt_of_eq _ (hx.prodMk hy) (by simp [hx0,hy0]; rfl)
  rw [show (v,w) = (v,(0:A)) + (0,w) by simp,map_add,e₃,e₄,zero_add] at he
  exact he


variable {x y : ℝ → A} {v w : A}

theorem deriv_dmu (hx : HasDerivAt x v 0) (hy : HasDerivAt y w 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    HasDerivAt (fun s => F.dmu (x s) (y s)) (w - F.E w) 0 := by
  rw [← F.dmu_zero]
  exact jet_pair (L := F.dmu) F.analytic_dmu
    (by simp [dmu,R,bracket]) (by simp [smul_sub]) hx hy hx0 hy0

theorem deriv_D (hx : HasDerivAt x v 0) (hy : HasDerivAt y w 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    HasDerivAt (fun s => F.D (x s) (y s)) (F.E w - w) 0 := by
  rw [← F.D_zero]
  exact jet_pair (L := F.D) F.analytic_D
    (by simp [D,adjoint,rotate,bracket]) (by simp [smul_sub]) hx hy hx0 hy0

omit [CompleteSpace A] in
theorem C_anchor (v : A) : F.C 0 v =
    ∑ i, F.w i • F.U i (bracket (F.T i v) (F.s i)) := by simp [C,adjoint]

theorem deriv_C (hx : HasDerivAt x v 0) (hy : HasDerivAt y w 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    HasDerivAt (fun s => F.C (x s) (y s)) (F.C 0 w) 0 := by
  refine jet_pair (L := F.C) F.analytic_C (by simp [C,R,adjoint,rotate,bracket])
    ?_ hx hy hx0 hy0
  intro r a
  simp only [C_anchor,bracket,map_smul,smul_mul_assoc,mul_smul_comm,←smul_sub,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _


theorem deriv_B (hx : HasDerivAt x v 0) (hx0 : x 0 = 0) :
    HasDerivAt (fun s => F.B (x s)) ((1/2:ℝ) • F.C 0 v) 0 := by
  rw [C_anchor, Finset.smul_sum]
  unfold B
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hi := (F.T i).hasFDerivAt.comp_hasDerivAt 0 hx
  have hz : (F.T i ∘ x) 0 = 0 := by simp [hx0]
  have hh : Regular ((F.T i ∘ x) 0) := by rw [hz]; exact regular_zero
  have hd : HasDerivAt (fun s => twirl (F.T i (x s)) (F.s i) - F.s i)
      ((1/2:ℝ) • bracket (F.T i v) (F.s i)) 0 := by
    convert! (((deriv_resolv hi hh).mul (hasDerivAt_const 0 (F.s i))).mul
      (deriv_resolv hi.neg hh.neg)).sub (hasDerivAt_const 0 (F.s i)) using 1
    simp [hx0,bracket,smul_sub,sub_eq_add_neg]
  rw [smul_comm,←map_smul]
  exact ((F.U i).hasFDerivAt.comp_hasDerivAt 0 hd).const_smul (F.w i)

end SynchronousBinary.Tsirelson.Response.Frame
