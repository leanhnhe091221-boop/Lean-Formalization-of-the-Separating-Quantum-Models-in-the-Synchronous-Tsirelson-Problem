import SynchronousBinary.Tsirelson.FlowSectionVarying

/-! Analytic maps entering the gauge residual on a varying product.
On the common regular set all of them evaluate coordinatewise. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞

def block (x : Z∞) (i : Fin 4) := rotate (F.T i x) (F.s i)
def mu (x : Z∞) := ∑ i, F.W i (F.block x i - F.s i)
def R (x v : Z∞) (i : Fin 4) := twirl (F.T i x) (F.T i v)
def dmu (x v : Z∞) := ∑ i, F.W i (bracket (F.R x v i) (F.block x i))
def B (x : Z∞) := ∑ i, F.W i (F.U i (twirl (F.T i x) (F.s i) - F.s i))
def adjoint (x : Z∞) (Y : Fin 4 → Z∞) := ∑ i, F.W i (F.U i
    (twirl (F.T i x) (bracket (rotate (-F.T i x) (Y i)) (F.s i))))
def C (x v : Z∞) := F.adjoint x (F.R x v)
def D (x g : Z∞) := F.adjoint x (fun _ => g)

theorem block_ev {x : lp A ∞} (h : F.Good x) (i : Fin 4) (j : ι) :
    F.block x i j = (F.F j).block (x j) i :=
  rotate_ev (h i) (F.s i) j

theorem mu_ev {x : lp A ∞} (h : F.Good x) (j : ι) :
    F.mu x j = (F.F j).mu (x j) := by
  unfold mu Frame.mu
  rw [Family.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [W_apply, lp.coeFn_sub, Pi.sub_apply, block_ev F h]
  rfl

theorem R_ev {x : lp A ∞} (h : F.Good x) (v : Z∞) (i : Fin 4) (j : ι) :
    F.R x v i j = (F.F j).R (x j) (v j) i :=
  twirl_ev (h i) (F.T i v) j

theorem dmu_ev {x : lp A ∞} (h : F.Good x) (v : Z∞) (j : ι) :
    F.dmu x v j = (F.F j).dmu (x j) (v j) := by
  unfold dmu Frame.dmu
  rw [Family.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (F.F j).w i • bracket (F.R x v i j) (F.block x i j) = _
  rw [R_ev F h, block_ev F h]

theorem B_ev {x : lp A ∞} (h : F.Good x) (j : ι) :
    F.B x j = (F.F j).B (x j) := by
  unfold B Frame.B
  rw [Family.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [W_apply,U_apply,lp.coeFn_sub,Pi.sub_apply,twirl_ev (h i)]
  rfl

theorem adjoint_ev {x : lp A ∞} (h : F.Good x) (Y : Fin 4 → Z∞) (j : ι) :
    F.adjoint x Y j = (F.F j).adjoint (x j) (fun i => Y i j) := by
  unfold adjoint Frame.adjoint
  rw [Family.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [W_apply,U_apply,twirl_ev (h i)]
  change (F.F j).w i • (F.F j).U i
    (twirl (F.T i x j) (bracket (rotate (-F.T i x) (Y i) j) (F.s i j))) = _
  rw [rotate_ev (h i).neg]
  rfl

theorem C_ev {x : lp A ∞} (h : F.Good x) (v : Z∞) (j : ι) :
    F.C x v j = (F.F j).C (x j) (v j) := by
  simp only [C,Frame.C,adjoint_ev F h,R_ev F h v]

theorem D_ev {x : lp A ∞} (h : F.Good x) (v : Z∞) (j : ι) :
    F.D x v j = (F.F j).D (x j) (v j) :=
  adjoint_ev F h (fun _ => v) j

variable [∀ j, CompleteSpace (A j)]

theorem analytic_block (i : Fin 4) : AnalyticAt ℝ (fun x => F.block x i) 0 :=
  analytic_rotate ((F.T i).analyticAt 0) (F.good_zero i) analyticAt_const

theorem analytic_mu : AnalyticAt ℝ F.mu 0 := by
  unfold mu
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((F.W i).analyticAt _).comp ((F.analytic_block i).sub analyticAt_const)

theorem analytic_B : AnalyticAt ℝ F.B 0 := by
  unfold B
  apply Finset.analyticAt_fun_sum
  intro i _
  have ht := analytic_twirl ((F.T i).analyticAt 0) (F.good_zero i)
    (analyticAt_const (v := F.s i))
  exact ((F.W i).analyticAt _).comp (((F.U i).analyticAt _).comp
    (ht.sub (analyticAt_const (v := F.s i))))

theorem analytic_R (i : Fin 4) : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.R z.1 z.2 i) 0 := by
  have ha : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.T i z.1) 0 :=
    ((F.T i).comp (ContinuousLinearMap.fst ℝ Z∞ Z∞)).analyticAt _
  exact analytic_twirl ha (F.good_zero i)
    (((F.T i).comp (ContinuousLinearMap.snd ℝ Z∞ Z∞)).analyticAt _)


theorem analytic_dmu : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.dmu z.1 z.2) 0 := by
  unfold dmu
  apply Finset.analyticAt_fun_sum
  intro i _
  have ht : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.block z.1 i) 0 :=
    AnalyticAt.comp (g := fun x => F.block x i) (F.analytic_block i) (f := fun z : Z∞ × Z∞ => z.1) ((ContinuousLinearMap.fst ℝ Z∞ Z∞).analyticAt 0)
  exact ((F.W i).analyticAt _).comp
    (((F.analytic_R i).mul ht).sub (ht.mul (F.analytic_R i)))

theorem analytic_adjoint {Y : Z∞ × Z∞ → Fin 4 → Z∞}
    (hY : ∀ i, AnalyticAt ℝ (fun z => Y z i) 0) :
    AnalyticAt ℝ (fun z => F.adjoint z.1 (Y z)) 0 := by
  unfold adjoint
  apply Finset.analyticAt_fun_sum
  intro i _
  have ha : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.T i z.1) 0 :=
    ((F.T i).comp (ContinuousLinearMap.fst ℝ Z∞ Z∞)).analyticAt _
  have hr := analytic_rotate ha.neg (F.good_zero i).neg (hY i)
  have hs : AnalyticAt ℝ (fun _ : Z∞ × Z∞ => F.s i) 0 := analyticAt_const
  have ht := analytic_twirl ha (F.good_zero i) ((hr.mul hs).sub (hs.mul hr))
  exact ((F.W i).analyticAt _).comp (((F.U i).analyticAt _).comp ht)

theorem analytic_C : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.C z.1 z.2) 0 :=
  F.analytic_adjoint (Y := fun z => F.R z.1 z.2) F.analytic_R

theorem analytic_D : AnalyticAt ℝ (fun z : Z∞ × Z∞ => F.D z.1 z.2) 0 :=
  F.analytic_adjoint (Y := fun z _ => z.2) (fun _ => (ContinuousLinearMap.snd ℝ Z∞ Z∞).analyticAt 0)

end SynchronousBinary.Tsirelson.Response.Flow.Varying
