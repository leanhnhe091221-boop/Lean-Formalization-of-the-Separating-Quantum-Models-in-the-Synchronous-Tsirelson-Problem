import SynchronousBinary.Tsirelson.AppendixAOpen
import SynchronousBinary.Tsirelson.AppendixAInverse

/-! The local inverse chart of Proposition 9.2. The Jacobian and separation
conditions hold throughout the open domain. The remaining labels and both
coefficient arrays are evaluated at the inverse physical parameters. -/
noncomputable section
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology Word
variable {n : ℕ} {x : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n}

abbrev Unused {ι : Type} (f : Option (Fin 8) → ι) := {i : ι // i ∉ Set.range f}

def other {ι : Type} (r : GapVector → ι → ℝ) (f : Option (Fin 8) → ι)
    (x : GapVector) (j : Unused f) : ℝ := r x j - r x (f none)

theorem selected_pos (hf : Function.Injective f) (ho : StrictLeast (r x) (f none)) (j : Fin 8) :
    0 < selected r f x j :=
  sub_pos.mpr (ho _ (fun h => Option.some_ne_none j (hf h)))

theorem other_pos (ho : StrictLeast (r x) (f none)) (j : Unused f) :
    0 < other r f x j := sub_pos.mpr (ho _ (fun h => j.property ⟨none,h.symm⟩))

theorem selected_analytic (h : AnalyticAt ℝ r x) :
    AnalyticAt ℝ (selected r f) x := by
  have hp (i : Rigid.Site n) : AnalyticAt ℝ (fun y => r y i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Rigid.Site n => ℝ) i).analyticAt _).comp h
  exact AnalyticAt.pi fun j => (hp (f (some j))).sub (hp (f none))

structure InverseChart (r : GapVector → Rigid.Site n → ℝ) (f : Option (Fin 8) → Rigid.Site n)
    (M R : GapVector → GapArray) (x : GapVector) where
  chart : GapChart (Unused f)
  params : GapVector → GapVector
  center : selected r f x ∈ chart.U
  start : params (selected r f x) = x
  left : ∀ᶠ y in 𝓝 x, params (selected r f y) = y
  right : ∀ z ∈ chart.U, selected r f (params z) = z
  analytic : ∀ z ∈ chart.U, AnalyticAt ℝ params z
  analyticRoots : ∀ z ∈ chart.U, AnalyticAt ℝ r (params z)
  rank : ∀ z ∈ chart.U, Function.Injective (fderiv ℝ (selected r f) (params z))
  good : ∀ z ∈ chart.U, GoodRootData n (params z) (r (params z))
  least : ∀ z ∈ chart.U, StrictLeast (r (params z)) (f none)
  M_eq : chart.M = M ∘ params
  R_eq : chart.R = R ∘ params
  unused_eq : chart.unused = other r f ∘ params

theorem inverse_chart (ha : AnalyticAt ℝ r x)
    (hr : ∀ᶠ y in 𝓝 x, GoodRootData n y (r y))
    (hf : Function.Injective f) (ho : StrictLeast (r x) (f none))
    (hi : Function.Injective (fderiv ℝ (selected r f) x))
    {M R : GapVector → GapArray}
    (hM : ∀ᶠ y in 𝓝 x, ContinuousAt M y) (hR : ∀ᶠ y in 𝓝 x, ContinuousAt R y)
    (hs : signedGaps (limitingCoefficients (selected r f x) (M x))) :
    Nonempty (InverseChart r f M R x) := by
  obtain ⟨g,hg,hga,hgl,hgr⟩ := gap_inverse (selected_analytic ha) hi
  have ht : Tendsto g (𝓝 (selected r f x)) (𝓝 x) := by
    have h := hga.continuousAt.tendsto
    rwa [hg] at h
  have hm := hM.self_of_nhds.tendsto.comp ht
  have hl : ∀ᶠ z in 𝓝 (selected r f x), signedGaps (limitingCoefficients z (M (g z))) := by
    apply hs.eventually (q := fun z => limitingCoefficients z (M (g z)))
    have hd (i) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm i) i).div
      (continuous_apply i).continuousAt.tendsto (selected_pos hf ho i).ne'
    exact fun i => (hd i).add (hd 7)

  obtain ⟨U,hU,hu,hm₀⟩ := eventually_nhds_iff.mp <|
    hgr.and <| hl.and <| ht.eventually <| hr.and <|
      (least_near ha.continuousAt ho).and <| ha.eventually_analyticAt.and <| hM.and hR
  have hright (z) (hz : z ∈ U) := (hU z hz).1.1
  have hc (z) (hz : z ∈ U) : ContinuousAt g z := (hU z hz).1.2.1.continuousAt
  have hbase (z) (hz : z ∈ U) := (hU z hz).2.2
  have hleast (z) (hz : z ∈ U) := (hbase z hz).2.1
  have har (z) (hz : z ∈ U) := (hbase z hz).2.2.1
  have hmc (z) (hz : z ∈ U) := (hbase z hz).2.2.2.1
  have hrc (z) (hz : z ∈ U) := (hbase z hz).2.2.2.2
  have hgc : ContinuousOn (other r f ∘ g) U := by
    intro z hz
    have cont (i) := (continuous_apply i).continuousAt.comp
      ((har z hz).continuousAt.comp (hc z hz))
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (cont j.val).sub (cont (f none))
  let T : GapChart (Unused f) :=
    { U := U
      M := M ∘ g
      R := R ∘ g
      unused := other r f ∘ g
      isOpen := hu
      mcont := fun z hz => ((hmc z hz).comp (hc z hz)).continuousWithinAt
      rcont := fun z hz => ((hrc z hz).comp (hc z hz)).continuousWithinAt
      gcont := hgc
      positive := fun z hz i => by
        have hpos := selected_pos hf (hleast z hz) i
        rwa [hright z hz] at hpos
      unused_pos := fun z hz => other_pos (hleast z hz)
      signs := fun z hz => (hU z hz).2.1 }
  exact ⟨⟨T,g,hm₀,hg,hgl,hright,fun z hz => (hU z hz).1.2.1,har,
    fun z hz => (hU z hz).1.2.2.2,fun z hz => (hbase z hz).1,hleast,rfl,rfl,rfl⟩⟩

end SynchronousBinary.Tsirelson.AppendixA
