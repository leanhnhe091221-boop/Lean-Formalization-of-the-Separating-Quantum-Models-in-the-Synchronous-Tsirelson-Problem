import SynchronousBinary.Tsirelson.ThresholdDensity
/-! Proposition 9.2 on a full neighborhood of the equal-weight reference field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA Matrix Rigid
open scoped Matrix.Norms.L2Operator Classical
variable {n : ℕ} {x : GapVector} {j : Fin 8 → ℕ} {p : Weights n}
  {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}

variable {f : Option (Fin 8) → Site n}

/-- One point in a line furnished by Proposition 9.2. The word condition
and both ratio bounds are recorded in the same `Selected` proof. -/
structure SelectedPoint (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n)
    (f : Option (Fin 8) → Site n) (x : GapVector)
    (k N : ℕ) (C H : ℝ) (p : LengthVector) : Prop where
  physical : ∀ᶠ y in 𝓝 x, FrameAt r V y ∧ GoodRootData n y (r y)
  roots : AnalyticAt ℝ r x
  rank : Function.Injective (fderiv ℝ (selected r f) x)
  least : StrictLeast (r x) (f none)
  gaps : selected r f x = fun i => H / p i
  arithmetic : Selected k N C H p (AppendixA.other r f x)
    (squareCoefficients p (arrayM (physicalWeights n) V f x) (arrayR (physicalWeights n) V f x))

/-- Complete lines may be chosen inside any given neighborhood. Both
constants in the ratio control are fixed as N tends to infinity. -/
def HasLinesIn (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n)
    (f : Option (Fin 8) → Site n) (W : Set GapVector) : Prop :=
  ∃ (a d : LengthVector) (c : ℝ) (k : ℕ) (K : ℝ),
    (∀ i, a i ≡ 1 [MOD 210]) ∧ (∀ i, 0 < d i) ∧ 0 < c ∧ 0 < K ∧
    ∃ᶠ N : ℕ in atTop, ∃ x ∈ W, SelectedPoint r V f x k N K (N*c) (lengths a d N)

lemma root_neighborhood (A : RealChart r V f x) :
    ∀ᶠ y in 𝓝 x, GoodRootData n y (r y) := by
  have hr := A.analyticRoots _ A.center
  rw [A.start] at hr
  have ht := (selected_analytic (f := f) hr).continuousAt.tendsto
  filter_upwards [A.left,ht.eventually_mem (A.chart.isOpen.mem_nhds A.center)] with y he hy
  have hg := A.good _ hy
  rw [he] at hg
  exact hg

lemma ChartArithmetic.selection (h : ChartArithmetic n) (hj : Legal (Threshold.Physical.dim n) j)
    (hx : AlgebraicIndependent ℚ x) (hr : FullRank r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y)
    (A : RealChart r V (labels hj) x) {W : Set GapVector} (hW : W ∈ 𝓝 x) :
    HasLinesIn r V (labels hj) W := by
  have hg := (hb.and (root_neighborhood A)).eventually_nhds
  obtain ⟨T,hc,ht⟩ := local_chart A (hg.and (show ∀ᶠ y in 𝓝 x, y ∈ W from hW))
  obtain ⟨a,P,hp,ha,hP⟩ := h hj hx hr T hc
    (fun _ hy => (ht _ hy).1.mono fun _ hh => hh.1)
  obtain ⟨d,c,k,K,hm,hd,hk,_,hf⟩ :=
    T.chart.dense_selection a ha P hP hp T.center Set.univ univ_mem
  refine ⟨a,d,c,k,K,ha,hd,hm,hk,hf.mono ?_⟩
  rintro N ⟨⟨hy,_⟩,hsel⟩
  obtain ⟨h₁,h₂⟩ := ht _ hy
  refine ⟨_,h₂,h₁,T.analyticRoots _ hy,T.rank _ hy,T.least _ hy,T.right _ hy,?_⟩
  rw [GapChart.coeff,T.unused_eq,T.M_eq,T.R_eq] at hsel
  exact hsel

def DenseSelection (n : ℕ) : Prop :=
  ∀ᶠ a in 𝓝 center, ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j),
    ∃ (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n),
      AnalyticAt ℝ r center ∧ r center = diagRoots (extended n center) ∧
      V center = 1 ∧ AnalyticAt ℝ V center ∧
      ∀ W ∈ 𝓝 a, HasLinesIn r V (labels hj) W

theorem dense_of_chart (h : ∀ᶠ n in atTop, ChartArithmetic n) :
    ∀ᶠ n in atTop, DenseSelection n := by
  filter_upwards [h,charts_near_center] with n hn hs
  let Q (a : GapVector) (j : Fin 8 → ℕ) :=
    ∀ hj : Legal (Threshold.Physical.dim n) j,
      ∃ (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n),
        AnalyticAt ℝ r center ∧ r center = diagRoots (extended n center) ∧
        V center = 1 ∧ AnalyticAt ℝ V center ∧
        ∀ W ∈ 𝓝 a, HasLinesIn r V (labels hj) W
  have hQ (j : Fin 8 → ℕ) : ∀ᶠ a in 𝓝 center, Q a j := by
    by_cases hj : Legal (Threshold.Physical.dim n) j
    · obtain ⟨r,V,hr,he,h₀,hv,hc⟩ := hs hj
      filter_upwards [hc] with a ha
      refine fun _ => ⟨r,V,hr,he,h₀,hv,?_⟩
      intro W hW
      obtain ⟨x,⟨hx,hrank,hb,⟨A⟩⟩,hWx⟩ := (ha.and_eventually (show ∀ᶠ y in 𝓝 a, y ∈ W from hW).eventually_nhds).exists
      exact hn.selection hj hx hrank hb A hWx
    · exact Eventually.of_forall fun _ h' => False.elim (hj h')
  have hb : ∀ᶠ a in 𝓝 center, ∀ z : Fin 8 → Site n, Q a (fun i => (z i).val) :=
    eventually_all.mpr fun _ => hQ _
  filter_upwards [hb] with a ha
  intro j hj
  exact ha (position hj) hj

end Physical
end SynchronousBinary.Tsirelson.Threshold
