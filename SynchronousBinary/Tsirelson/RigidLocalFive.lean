import SynchronousBinary.Tsirelson.RigidBranch
import SynchronousBinary.Tsirelson.RigidNearbyFive
import SynchronousBinary.Tsirelson.RigidChainM

/-! Transfer from open charts to the case-I threshold data. The five
field coefficients may be reset to the diagonal values before choosing
an analytic branch, because admissibility uses only the three weights. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter Topology Threshold.Physical
open AppendixA (Matches pad8 weightsOf AdmissibleAt)
variable {m : ℕ} {j : Fin 8 → ℕ}

lemma WeightFamily.limit_diag (f : WeightFamily m) :
    Tendsto (fun k => diagPoint (f.weights k)) atTop (𝓝 center) := by
  have hv (k : ℕ) : (f.weights k).v = f.params k 0 := (f.match_params k).v
  have hw (k : ℕ) : (f.weights k).w = f.params k 1 := (f.match_params k).w
  have hz (k : ℕ) : (f.weights k).z = f.params k 2 := (f.match_params k).z
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun k => (f.weights k).v) atTop (𝓝 (center 0))
    simp only [hv]; exact tendsto_pi_nhds.mp f.limit 0
  · change Tendsto (fun k => (f.weights k).w) atTop (𝓝 (center 1))
    simp only [hw]; exact tendsto_pi_nhds.mp f.limit 1
  · change Tendsto (fun k => (f.weights k).z) atTop (𝓝 (center 2))
    simp only [hz]; exact tendsto_pi_nhds.mp f.limit 2
  all_goals exact tendsto_const_nhds

def reweight (x y : Word.GapVector) : Word.GapVector :=
  ![y 0,y 1,y 2,x 3,x 4,x 5,x 6,x 7]

lemma reweight_continuous (x : Word.GapVector) : Continuous (reweight x) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  all_goals exact continuous_const

lemma reweight_eq {x : Word.GapVector} {p : Weights m} (h : Matches p (pad8 x)) :
    reweight x (diagPoint p) = x := by
  have hv : p.v = x 0 := h.v
  have hw : p.w = x 1 := h.w
  have hz : p.z = x 2 := h.z
  funext i
  fin_cases i
  · exact hv
  · exact hw
  · exact hz
  all_goals rfl

lemma admissible_diag {x : Word.GapVector} {p : Weights m} (h : Matches p (pad8 x))
    (ha : ∀ᶠ y in 𝓝 x, AdmissibleAt m y) :
    ∀ᶠ y in 𝓝 (diagPoint p), AdmissibleAt m y := by
  have he : Tendsto (reweight x) (𝓝 (diagPoint p)) (𝓝 x) := by
    have ht := (reweight_continuous x).tendsto (diagPoint p)
    rwa [reweight_eq h] at ht
  filter_upwards [he.eventually ha] with y hy
  obtain ⟨q,hq,hg⟩ := hy
  exact ⟨q,⟨hq.u,hq.v,hq.w,hq.z,hq.sign,hq.different,rfl,rfl⟩,hg⟩

lemma WeightFamily.admissible_diag (f : WeightFamily m) :
    ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 (diagPoint (f.weights k)), AdmissibleAt m y := by
  filter_upwards [f.limit.eventually (AppendixA.admissible_near m center_weights)] with k hk
  exact Rigid.admissible_diag (f.match_params k) (hk (f.independent k))

theorem WeightFamily.eventually_directions (f : WeightFamily m)
    (h : ∀ᶠ k in atTop, DirectionsFive (f.weights k).a (f.weights k).b
      (f.weights k).h (f.weights k).g j) : NearbyFive m j := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  refine ⟨fun k => (f.weights (k+l)).a, fun k => (f.weights (k+l)).b,
    fun k => (f.weights (k+l)).h, fun k => (f.weights (k+l)).g,
    f.limit_a.comp (tendsto_add_atTop_nat l), f.limit_b.comp (tendsto_add_atTop_nat l),
    fun k => ⟨(f.weights (k+l)).hb.ne',(f.good (k+l)).h_ne,(f.good (k+l)).g_ne,hl _ ?_⟩⟩
  omega

theorem physical_input_five_local
    (h : ∀ᶠ m : ℕ in atTop, ∀ j, Legal (dim m) j →
      ∀ᶠ x in 𝓝 center, ∀ p : Weights m, diagPoint p = x → GoodWeights p →
      (∀ᶠ y in 𝓝 (diagPoint p), AdmissibleAt m y) → Word.signedGaps (diagonalQ p j) →
      DirectionsFive p.a p.b p.h p.g j) : PhysicalInputFive := by
  filter_upwards [h] with m hm j hj
  obtain ⟨f⟩ := weight_family m
  apply f.eventually_directions
  filter_upwards [f.limit_diag.eventually (hm j hj),f.admissible_diag] with k hk ha
  exact hk _ rfl (f.good k) ha (f.signs hj k)

theorem signed_branch {p : Weights m} (hp : GoodWeights p) (hj : Legal (dim m) j)
    {r : Word.GapVector → Site m → ℝ} {M : Word.GapVector → Word.GapArray}
    (hr : ContinuousAt r (diagPoint p)) (he : r (diagPoint p) = diagRoots p)
    (hM : ContinuousAt M (diagPoint p)) (h₀ : ∀ i, M (diagPoint p) i i = diagonalM p j i) :
    ∀ᶠ x in 𝓝 (diagPoint p),
      Word.signedGaps (Word.limitingCoefficients (AppendixA.selected r (labels hj) x) (M x)) := by
  refine signed_extension hp.small.le hj ?_ hM (congrFun (selected_diag hj he)) h₀
  exact continuousAt_pi.mpr fun i => ((continuous_apply _).continuousAt.comp hr).sub
    ((continuous_apply _).continuousAt.comp hr)

end SynchronousBinary.Tsirelson.Rigid
