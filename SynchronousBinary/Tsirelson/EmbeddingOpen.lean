import SynchronousBinary.Tsirelson.RigidEigenAnalytic
import SynchronousBinary.Tsirelson.AppendixAWeights

/-! The admissible case-I weights form an open set in the eight
physical parameters. In a neighborhood with slope bounded away
from zero only finitely many endpoint resonances are possible. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology Rigid _root_.SynchronousBinary.Tsirelson.Word
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {x : GapVector}

private theorem resonance_near {b c : GapVector → ℝ}
    (hb : ContinuousAt b x) (hc : ContinuousAt c x) (hp : 0 < b x) :
    ∀ᶠ y in 𝓝 x, ∀ m : ℕ, (m:ℝ)*b y = c y → (m:ℝ)*b x = c x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c x / b x)
  have h : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.range N, (m:ℝ)*b y = c y → (m:ℝ)*b x = c x := by
    apply (Filter.eventually_all_finset _).mpr
    intro m _
    by_cases h : (m:ℝ)*b x = c x
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(continuousAt_const.mul hb).sub hc |>.eventually_ne
      (sub_ne_zero.mpr h)] with y hy he
    exact (hy (sub_eq_zero.mpr he)).elim
  filter_upwards [h,(hc.div hb hp.ne').eventually_lt continuousAt_const hN,
    continuousAt_const.eventually_lt hb hp] with y hy hlt hy' m he
  apply hy _ (Finset.mem_range.mpr ?_) he
  change c y / b y < N at hlt
  rw [← he,mul_div_cancel_right₀ _ hy'.ne'] at hlt
  exact_mod_cast hlt

private def side (u v : ℝ) : Fin 4 → ℝ := ![u+v,-(u+v),u-v,-(u-v)]

private theorem side_mem (u v : ℝ) (i : Fin 4) : side u v i ∈ Ends u v := by
  fin_cases i <;> simp [side,Ends]

private theorem side_of_mem {a u v : ℝ} (ha : a ∈ Ends u v) :
    ∃ i : Fin 4, a = side u v i := by
  rcases ha with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

private theorem side_cont {u v : GapVector → ℝ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (i : Fin 4) : ContinuousAt (fun y => side (u y) (v y) i) x := by
  fin_cases i
  · exact hu.add hv
  · exact (hu.add hv).neg
  · exact hu.sub hv
  · exact (hu.sub hv).neg

private theorem pair_near {b u v w z : GapVector → ℝ}
    (hb : ContinuousAt b x) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hw : ContinuousAt w x) (hz : ContinuousAt z x) (hp : 0 < b x) :
    ∀ᶠ y in 𝓝 x, ∀ i j : Fin 4, ∀ m : ℕ,
      (m:ℝ)*b y = side (u y) (v y) i + side (w y) (z y) j →
      (m:ℝ)*b x = side (u x) (v x) i + side (w x) (z x) j :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    resonance_near hb ((side_cont hu hv i).add (side_cont hw hz j)) hp

private theorem same_near {b u v : GapVector → ℝ}
    (hb : ContinuousAt b x) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hp : 0 < b x) (hs : NoSame (Ends (u x) (v x)) (b x)) :
    ∀ᶠ y in 𝓝 x, NoSame (Ends (u y) (v y)) (b y) := by
  filter_upwards [pair_near hb hu hv hu hv hp] with y h m hm he a ha d hd
  obtain ⟨i,rfl⟩ := side_of_mem ha
  obtain ⟨j,rfl⟩ := side_of_mem hd
  exact fun e => hs m hm he _ (side_mem _ _ i) _ (side_mem _ _ j) (h i j m e)

private theorem mixed_near {b u v w z : GapVector → ℝ}
    (hb : ContinuousAt b x) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hw : ContinuousAt w x) (hz : ContinuousAt z x)
    (hp : 0 < b x) (hu' : 0 < u x) (hv' : 0 < v x)
    (hs : Mixed (Ends (u x) (v x)) (Ends (w x) (z x)) (u x+v x) (b x) n) :
    ∀ᶠ y in 𝓝 x, Mixed (Ends (u y) (v y)) (Ends (w y) (z y)) (u y+v y) (b y) n := by
  filter_upwards [pair_near hb hu hv hw hz hp] with y h m hm he a ha d hd eq
  obtain ⟨i,rfl⟩ := side_of_mem ha
  obtain ⟨j,rfl⟩ := side_of_mem hd
  obtain ⟨hn,hi⟩ := hs m hm he _ (side_mem _ _ i) _ (side_mem _ _ j) (h i j m eq)
  refine ⟨hn,?_⟩
  fin_cases i
  · rfl
  all_goals simp [side] at hi; linarith

private theorem interior_near {b : GapVector → ℝ} (hb : ContinuousAt b x)
    (h : Interior 1 (x 0) (x 1) (x 2) (b x) n) :
    ∀ᶠ y in 𝓝 x, Interior 1 (y 0) (y 1) (y 2) (b y) n := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.Icc 1 (2*n),
      if k % 2 = 0 then |1-y 0| < |1+y 0-k*b y| ∧ |1+y 0-k*b y| < 1+y 0
      else |y 1-y 2| < |1+y 0-k*b y| ∧ |1+y 0-k*b y| < y 1+y 2 := by
    apply (Filter.eventually_all_finset _).mpr
    intro k hk
    have hi := h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    have hx : ContinuousAt (fun y : GapVector => |1+y 0-k*b y|) x :=
      ((continuousAt_const.add (continuous_apply 0).continuousAt).sub
        (continuousAt_const.mul hb)).abs
    by_cases he : k % 2 = 0
    · rw [if_pos he] at hi
      simp only [he,if_true]
      have ha : ContinuousAt (fun y : GapVector => |1-y 0|) x :=
        (continuousAt_const.sub (continuous_apply 0).continuousAt).abs
      have hc : ContinuousAt (fun y : GapVector => 1+y 0) x :=
        continuousAt_const.add (continuous_apply 0).continuousAt
      exact (ha.eventually_lt hx hi.1).and (hx.eventually_lt hc hi.2)
    · rw [if_neg he] at hi
      simp only [he,if_false]
      have ha : ContinuousAt (fun y : GapVector => |y 1-y 2|) x := by fun_prop
      have hc : ContinuousAt (fun y : GapVector => y 1+y 2) x := by fun_prop
      exact (ha.eventually_lt hx hi.1).and (hx.eventually_lt hc hi.2)
  exact hall.mono fun _ hy k hk ht => hy k (Finset.mem_Icc.mpr ⟨hk,ht⟩)

/-- Openness at every admissible physical field, including points with
arithmetic relations among the parameters. -/
theorem AdmissibleAt.eventually (h : AdmissibleAt n x) :
    ∀ᶠ y in 𝓝 x, AdmissibleAt n y := by
  obtain ⟨p,hm,hl,hr,hc,hd⟩ := h
  let b := fun y => slope n (weightsOf y)
  have hb : ContinuousAt b x := (slope_continuous n).continuousAt.comp
    (continuous_pi fun i => continuous_apply (weightIndex i)).continuousAt
  have hv : p.v = x 0 := hm.v
  have hw : p.w = x 1 := hm.w
  have hz : p.z = x 2 := hm.z
  have he : p.b = b x := Matches_b hm
  have hu := p.hu
  have hp := p.hb
  have hi := p.inside
  have hv' := p.hv
  have hw' := p.hw
  have hz' := p.hz
  simp only [hm.u,hv,hw,hz,hm.sign,he] at hu hp hi hv' hw' hz' hl hr hc hd
  have hu₀ : ContinuousAt (fun _ : GapVector => (1:ℝ)) x := continuousAt_const
  have hcoord (i : Fin 8) : ContinuousAt (fun y : GapVector => y i) x :=
    (continuous_apply i).continuousAt
  have hn : ContinuousAt (fun y : GapVector => y 1 + (-1:ℝ)*y 2) x := by fun_prop
  filter_upwards [same_near hb hu₀ (hcoord 0) hp hl,
    same_near hb (hcoord 1) (hcoord 2) hp hr,
    mixed_near hb hu₀ (hcoord 0) (hcoord 1) (hcoord 2) hp hu hv' hc,
    hn.eventually_ne hd,interior_near hb hi,continuousAt_const.eventually_lt hb hp,
    continuousAt_const.eventually_lt (hcoord 0) hv',continuousAt_const.eventually_lt (hcoord 1) hw',
    continuousAt_const.eventually_lt (hcoord 2) hz'] with y hy₁ hy₂ hy₃ hy₄ hy₅ hy₆ hy₇ hy₈ hy₉
  have hbal : size n * b y = 1+y 0+y 1+(-1)*y 2 := by
    change size n * ((1+y 0+y 1-y 2)/size n) = _
    rw [mul_div_cancel₀ _ (size_pos n).ne']
    ring
  have hne : y 1 ≠ y 2 := by
    change y 1+(-1)*y 2 ≠ 0 at hy₄
    exact sub_ne_zero.mp (by simpa [sub_eq_add_neg] using hy₄)
  exact ⟨⟨1,y 0,y 1,y 2,b y,-1,hu,hy₇,hy₈,hy₉,hy₆,by norm_num,hbal,hy₅⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,hne,rfl,rfl⟩,hy₁,hy₂,hy₃,hy₄⟩

end SynchronousBinary.Tsirelson.AppendixA
