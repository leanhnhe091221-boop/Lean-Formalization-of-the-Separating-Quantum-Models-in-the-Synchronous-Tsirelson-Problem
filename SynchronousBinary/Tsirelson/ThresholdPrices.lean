import SynchronousBinary.Tsirelson.ThresholdSelection
/-! First variations of the prices without any sign or ratio hypotheses. -/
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
open ScalarTrace
variable {f : Option (Fin 8) → Site n}

def allGaps (r : GapVector → Site n → ℝ) (f : Option (Fin 8) → Site n)
    (y : GapVector) : Labels f → ℝ :=
  Sum.elim (selected r f y) (AppendixA.other r f y)

lemma gap_withRoot (hf : Function.Injective f) (i : Option (Labels f)) :
    withRoot 0 (allGaps r f x) i =
      r x (allSites hf i) - r x (allSites hf none) := by
  rcases i with (_|i|j)
  · exact (sub_self _).symm
  · rfl
  · rfl

lemma gap_separated (hf : Function.Injective f) (hs : AppendixA.Separated (r x)) :
    Shift.Separated (allGaps r f x) := by
  have hi := (allSites hf).injective
  constructor
  · intro a b hab
    rw [gap_withRoot hf,gap_withRoot hf] at hab
    exact hi (hs.1 (sub_left_inj.mp hab))
  intro a b k l hab he
  simp only [gap_withRoot hf, sub_sub_sub_cancel_right] at he
  have hkl : allSites hf k ≠ allSites hf l := by
    intro eq
    rw [eq,sub_self] at he
    exact hab (hi (hs.1 (sub_eq_zero.mp he)))
  obtain ⟨h₁,h₂⟩ := hs.2 _ _ _ _ (hi.ne hab) hkl he
  exact ⟨hi h₁,hi h₂⟩

def path (x v : GapVector) (t : ℝ) := x + t • v

@[simp] lemma path_zero (x v : GapVector) : path x v 0 = x := by simp [path]

lemma path_derivative (x v : GapVector) : HasDerivAt (path x v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

/-- Only the derivative of the selected gaps has to be prescribed. The
same physical velocity gives convergent difference quotients for every gap. -/
lemma choose_prices (hr : AnalyticAt ℝ r x)
    (hd : Function.Injective (fderiv ℝ (selected r f) x)) (g : Labels f → ℝ) :
    ∃ (v : GapVector) (p : Labels f → ℝ), (∀ i ∈ Set.range (pick (Unused f)), p i = g i) ∧
      ∀ i, Tendsto (fun t : ℝ => 2*(t⁻¹ * (allGaps r f (path x v t) i - allGaps r f x i)))
        (𝓝[>] 0) (𝓝 (p i)) := by
  let D := (fderiv ℝ (selected r f) x).toLinearMap
  have hi : Function.Injective D := hd
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp hi)
    (fun i => g (.inl i) / 2)
  have h := (selected_analytic (f := f) hr).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (path_derivative x v) (path_zero x v).symm
  have h' : HasDerivAt (selected r f ∘ path x v) (D v) 0 := h
  rw [hv] at h'
  let F := fun i t => allGaps r f (path x v t) i
  have hF (i : Labels f) : DifferentiableAt ℝ (F i) 0 := by
    rcases i with i|i
    · exact (hasDerivAt_pi.mp h' i).differentiableAt
    · have hh := hr.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (path_derivative x v) (path_zero x v).symm
      exact ((hasDerivAt_pi.mp hh i.val).sub (hasDerivAt_pi.mp hh (f none))).differentiableAt
  refine ⟨v,fun i => 2 * deriv (F i) 0,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have h₁ : HasDerivAt (F (.inl i)) (g (.inl i) / 2) 0 := hasDerivAt_pi.mp h' i
    change 2 * deriv (F (.inl i)) 0 = g (.inl i)
    rw [h₁.deriv]
    ring
  · intro i
    simpa only [F,zero_add,smul_eq_mul,path_zero] using
      ((hF i).hasDerivAt.tendsto_slope_zero_right.const_mul 2)

end Physical
end SynchronousBinary.Tsirelson.Threshold
