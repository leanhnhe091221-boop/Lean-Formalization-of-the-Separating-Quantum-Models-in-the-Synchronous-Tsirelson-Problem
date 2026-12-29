import SynchronousBinary.Tsirelson.GapMotion
import SynchronousBinary.Tsirelson.ThresholdSpectral
import SynchronousBinary.Tsirelson.WordShiftMoving

/-! A simultaneous realization of the selected and residual gap derivatives
in the physical coordinates of §7, including all unused spectral labels. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open Matrix Filter Topology _root_.SynchronousBinary.Tsirelson.Word Threshold.Physical ScalarTrace
open scoped Classical Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {r : GapVector → Rigid.Site n → ℝ} {f : Option (Fin 8) → Rigid.Site n}
    {w : GapVector → Rigid.Weights n} {V : GapVector → Rigid.Mat n} {x y : GapVector}

def BasisAt (w : GapVector → Rigid.Weights n) (V : GapVector → Rigid.Mat n)
    (r : GapVector → Rigid.Site n → ℝ) (p : GapVector) : Prop :=
  ContinuousAt V p ∧ (V p)ᵀ * V p = 1 ∧
    (w p).field (p 3) (p 4) (p 5) (p 6) (p 7) * V p = V p * diagonal (r p)

variable (A : InverseChart r f (arrayM w V f) (arrayR w V f) x)
    (hf : Function.Injective f)
    (hw : ∀ y ∈ A.chart.U, ∀ᶠ z in 𝓝 (A.params y), Matches (w z) (pad8 z))
    (hv : ∀ y ∈ A.chart.U, BasisAt w V r (A.params y))

include hv in
lemma diagonal_at {z : GapVector} (hz : z ∈ A.chart.U)
    (t : ℝ) (ht : 0 < t) (y : GapVector) :
    Shift.DiagonalAt (w (A.params z)) (V (A.params z)) (allSites hf)
      (paramsAt w (A.params z)) t (r (A.params z) (f none))
      (costs A.chart y) (fun i => 2*(t⁻¹ * (costs A.chart z i - costs A.chart y i))) := by
  refine ⟨rfl,?_⟩
  intro i j
  have hh := hv z hz
  rw [paramsAt,Rigid.Weights.field_eval,Matrix.mul_assoc,hh.2.2,
    ← Matrix.mul_assoc,hh.2.1,Matrix.one_mul,diagonal_apply]
  simp only [(allSites hf).injective.eq_iff]
  split_ifs with h
  · have e := costs_place A hf hz i
    have h₀ : allSites hf none = f none := rfl
    rw [h₀] at e
    cases i with
    | none => simp [withRoot,h₀]
    | some i =>
      simp only [withRoot,Option.elim_some] at e ⊢
      field_simp
      linarith
  · rfl

include hw hv in
theorem motion (hy : y ∈ A.chart.U) (g : Labels f → ℝ) :
    Nonempty (Shift.Motion (w (A.params y)) (V (A.params y)) (paramsAt w (A.params y))
      (allSites hf) (costs A.chart y) (Set.range (pick (Unused f))) g) := by
  obtain ⟨t,ht,ht'⟩ := motion_choice A hy g
  obtain ⟨p,hp,hp'⟩ := motion_prices A hy g
  let u k := motionLine y g (t k)
  let Y k := A.params (u k)
  have hz : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hY : Tendsto Y atTop (𝓝 (A.params y)) := (motion_near A hy g).comp hz
  have hc := weight_continuous (hw y hy)
  have hy' := tendsto_pi_nhds.mp hY
  refine ⟨{ W := w ∘ Y
            B := V ∘ Y
            A := paramsAt w ∘ Y
            t := t
            μ := fun k => r (Y k) (f none)
            f := p
            price := fun k i => 2*((t k)⁻¹ * (costs A.chart (u k) i - costs A.chart y i))
            orth := fun k => (hv _ (ht' k).2).2.1
            pos := fun k => (ht' k).1
            lim := hz
            weights := ⟨hc.u.tendsto.comp hY,hc.v.tendsto.comp hY,hc.w₃.tendsto.comp hY,
              hc.w₄.tendsto.comp hY,hc.b.tendsto.comp hY⟩
            basis := (hv _ hy).1.tendsto.comp hY
            start := rfl
            diag := fun k => diagonal_at A hf hv (ht' k).2 _ (ht' k).1 y
            a₂ := hy' 3
            a₁ := hy' 4
            u := hy' 5
            v := hy' 6
            z := hy' 7
            prices := fun i => (hp' i).comp ht
            select := hp }⟩

include hw hv hf in
theorem physical_rule : ChartRule A.chart := by
  intro y hy
  have hV := (hv y hy).2.1
  obtain ⟨q,hq,had⟩ := (A.good y hy).1
  have ha : Rigid.Admissible (w (A.params y)) := by
    rw [matches_unique (hw y hy).self_of_nhds hq]
    exact had
  let o := allSites hf
  let a := paramsAt w (A.params y)
  refine ⟨separated A hf hy,realKernel (w (A.params y)) _ hV o a,?_,?_,?_⟩
  · rw [A.M_eq]
    funext i j
    rw [realM]
    rfl
  · rw [A.R_eq]
    funext i j
    rw [realR]
    rfl
  · intro κ hk hu
    exact Shift.deformation_of_motion ha hV hk hu (motion A hf hw hv hy)

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
