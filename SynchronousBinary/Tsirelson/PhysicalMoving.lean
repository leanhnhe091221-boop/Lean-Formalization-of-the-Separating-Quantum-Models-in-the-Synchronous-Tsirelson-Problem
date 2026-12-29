import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.PhysicalFrame
import SynchronousBinary.Tsirelson.RigidMoving
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-! The physical generators and their trace adjoints remain bounded
under a change of parameters, simultaneously for all amplifications. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Op (ι : Type*) [Fintype ι] := Mat ι →L[ℂ] Mat ι

private def op (F : Mat ι →ₗ[ℂ] Mat ι) : Op ι := F.toContinuousLinearMap

private lemma op_D : Continuous (fun s : Mat ι => op (D s)) := by
  let L : Mat ι →ₗ[ℂ] Op ι := {
    toFun := fun s => op (D s)
    map_add' := by
      intro s t
      apply ContinuousLinearMap.ext
      intro X
      change X * (s+t) - (s+t) * X = X*s-s*X + (X*t-t*X)
      rw [mul_add,add_mul,add_sub_add_comm]
    map_smul' := by
      intro z s
      apply ContinuousLinearMap.ext
      intro X
      change X * (z • s) - (z • s) * X = z • (X*s-s*X)
      rw [mul_smul_comm,smul_mul_assoc,smul_sub] }
  exact L.continuous_of_finiteDimensional

private lemma op_lap (p : Block ι) :
    op p.lap = op E + ∑ i, op (D (p.s i)) * op (D (p.s i)) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [_root_.add_apply,_root_.sum_apply]
  exact p.lap_apply X

variable [Nonempty ι]
private def lapUnit (p : Block ι) : (Op ι)ˣ where
  val := op p.lap
  inv := op p.R
  val_inv := by
    apply ContinuousLinearMap.ext
    exact p.lap_R
  inv_val := by
    apply ContinuousLinearMap.ext
    exact p.R_lap

private lemma op_R (p : Block ι) : Ring.inverse (op p.lap) = op p.R :=
  Ring.inverse_unit (lapUnit p)

private lemma op_T (p : Block ι) (i : Fin 4) :
    op (p.T i) = (p.w i)⁻¹ • (op (D (p.s i)) * op p.R) := by
  apply ContinuousLinearMap.ext
  exact p.T_apply i

private lemma op_U (p : Block ι) (i : Fin 4) :
    op (p.U i) = -(p.w i)⁻¹ • (op p.R * op (D (p.s i))) := by
  apply ContinuousLinearMap.ext
  exact p.U_apply i

omit [Nonempty ι] in
private lemma mass_tendsto {F : ℕ → Mat ι →ₗ[ℂ] Mat ι} {G : Mat ι →ₗ[ℂ] Mat ι}
    (h : Tendsto (fun k => op (F k)) atTop (𝓝 (op G))) :
    Tendsto (fun k => mass (F k)) atTop (𝓝 (mass G)) := by
  unfold mass
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ => ?_
  have ha : Continuous (fun L : Op ι => L (single i j 1)) :=
    continuous_id.clm_apply continuous_const
  have hb : Continuous (fun X : Mat ι => X m l) := (continuous_apply l).comp (continuous_apply m)
  exact ((hb.comp ha).norm.continuousAt.tendsto.comp h)

theorem mass_converges {p : Block ι} {q : ℕ → Block ι}
    (hs : ∀ i, Tendsto (fun k => (q k).s i) atTop (𝓝 (p.s i)))
    (hw : ∀ i, Tendsto (fun k => (q k).w i) atTop (𝓝 (p.w i))) (i : Fin 4) :
    Tendsto (fun k => mass ((q k).T i)) atTop (𝓝 (mass (p.T i))) ∧
    Tendsto (fun k => mass ((q k).U i)) atTop (𝓝 (mass (p.U i))) := by
  have hd (j : Fin 4) := (op_D.tendsto (p.s j)).comp (hs j)
  have hl : Tendsto (fun k => op (q k).lap) atTop (𝓝 (op p.lap)) := by
    simp only [op_lap]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => (hd j).mul (hd j))
  have hr : Tendsto (fun k => op (q k).R) atTop (𝓝 (op p.R)) := by
    have hi : ContinuousAt Ring.inverse (op p.lap) :=
      NormedRing.inverse_continuousAt (lapUnit p)
    simpa only [Function.comp_def,op_R] using hi.tendsto.comp hl
  have hw' := (hw i).inv₀ (p.weights i).ne'
  constructor
  · apply mass_tendsto
    simp only [op_T]
    exact hw'.smul ((hd i).mul hr)
  · apply mass_tendsto
    simp only [op_U]
    exact hw'.neg.smul (hr.mul (hd i))

theorem control_moving {n : ℕ} {w : Rigid.Weights n} {q : ℕ → Rigid.Weights n}
    (h : Rigid.Converges q w) (i : Fin 4) :
    Tendsto (fun k => mass ((ofWeights (q k)).T i)) atTop (𝓝 (mass ((ofWeights w).T i))) ∧
    Tendsto (fun k => mass ((ofWeights (q k)).U i)) atTop (𝓝 (mass ((ofWeights w).U i))) := by
  obtain ⟨h₁,h₂⟩ := Rigid.pair_converges (q := fun k => (q k).first) (p := w.first)
    h.u h.v h.coords (fun _ => rfl) (fun _ => rfl)
  obtain ⟨h₃,h₄⟩ := Rigid.pair_converges (q := fun k => (q k).second) (p := w.second)
    h.w h.z (fun j => h.b.sub (h.coords j)) (fun _ => rfl) (fun _ => rfl)
  apply mass_converges (p := ofWeights w) (q := fun k => ofWeights (q k))
  · intro j
    have hc : Rigid.MatConverges (fun k => realS (q k) j) (realS w j) := by
      fin_cases j
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    exact (Complex.continuous_ofReal.tendsto _).comp (hc a b)
  · intro j
    fin_cases j
    · exact h.u
    · exact h.v
    · exact h.w
    · exact h.z

omit [Nonempty ι] in
lemma mass_nonneg (F : Mat ι →ₗ[ℂ] Mat ι) : 0 ≤ mass F := by
  unfold mass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

universe u
/-- A single bound for all nearby physical generators, their adjoints
and the conditional expectation, for every auxiliary algebra. -/
theorem moving_bound {n : ℕ} {w : Rigid.Weights n} {q : ℕ → Rigid.Weights n}
    (h : Rigid.Converges q w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop, ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A], let F := (ofWeights (q k)).frame A
      ‖F.E‖ ≤ K ∧ ∀ i, ‖F.T i‖ ≤ K ∧ ‖F.U i‖ ≤ K := by
  let M := mass (E (ι := Rigid.Site n))
  let B (i : Fin 4) := mass ((ofWeights w).T i) + mass ((ofWeights w).U i)
  let K := M + ∑ i, B i
  have hm : 0 ≤ M := mass_nonneg E
  have hb (i) : 0 ≤ B i := add_nonneg (mass_nonneg _) (mass_nonneg _)
  have hk : M ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)
  have hi (i) : B i ≤ K :=
    (Finset.single_le_sum (f := B) (fun j _ => hb j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hm)
  have hk' : K < K + 1 := lt_add_one K
  have hall : ∀ᶠ k in atTop, ∀ i,
      mass ((ofWeights (q k)).T i) ≤ K + 1 ∧ mass ((ofWeights (q k)).U i) ≤ K + 1 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨ht,hu⟩ := control_moving h i
    exact (ht.eventually_le_const ((le_add_of_nonneg_right
      (mass_nonneg ((ofWeights w).U i))).trans_lt
      ((hi i).trans_lt hk'))).and
      (hu.eventually_le_const ((le_add_of_nonneg_left
        (mass_nonneg ((ofWeights w).T i))).trans_lt
        ((hi i).trans_lt hk')))
  refine ⟨K+1,(hm.trans hk).trans_lt hk',?_⟩
  filter_upwards [hall] with k ht
  intro A _ _ _
  exact ⟨(norm_amplify (A := A) E).trans (hk.trans hk'.le),fun i =>
    ⟨(norm_amplify (A := A) ((ofWeights (q k)).T i)).trans (ht i).1,
      (norm_amplify (A := A) ((ofWeights (q k)).U i)).trans (ht i).2⟩⟩

end SynchronousBinary.Tsirelson.Physical
