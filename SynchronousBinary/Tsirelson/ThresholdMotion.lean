import SynchronousBinary.Tsirelson.ThresholdPrices
/-! Proposition 9.1 for arbitrary admissible physical branches of full gap rank. -/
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
variable {f : Option (Fin 8) → Site n} {y : GapVector}

lemma price_diagonal (hf : Function.Injective f) (hb : FrameAt r V y)
    {t : ℝ} (ht : 0 < t) :
    Shift.DiagonalAt (physicalWeights n y) (V y) (allSites hf)
      (paramsAt (physicalWeights n) y) t (r y (f none)) (allGaps r f x)
      (fun i => 2*(t⁻¹ * (allGaps r f y i - allGaps r f x i))) := by
  refine ⟨rfl,?_⟩
  intro i j
  have he : (physicalWeights n y).field (y 3) (y 4) (y 5) (y 6) (y 7) * V y =
      V y * diagonal (r y) := hb.eigen
  rw [paramsAt,Weights.field_eval,Matrix.mul_assoc,he,← Matrix.mul_assoc,hb.orth,
    Matrix.one_mul,diagonal_apply]
  simp only [(allSites hf).injective.eq_iff]
  split_ifs
  · have hg := gap_withRoot (r := r) (x := y) hf i
    have h₀ : allSites hf none = f none := rfl
    rw [h₀] at hg
    cases i with
    | none => simp [withRoot,h₀]
    | some i =>
      simp only [withRoot,Option.elim_some] at hg ⊢
      field_simp
      linarith
  · rfl

lemma physical_motion (hf : Function.Injective f)
    (hr : AnalyticAt ℝ r x) (hd : Function.Injective (fderiv ℝ (selected r f) x))
    (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y) (g : Labels f → ℝ) :
    Nonempty (Shift.Motion (physicalWeights n x) (V x) (paramsAt (physicalWeights n) x)
      (allSites hf) (allGaps r f x) (Set.range (pick (Unused f))) g) := by
  obtain ⟨v,p,hp,hs⟩ := choose_prices hr hd g
  have ht : Tendsto (path x v) (𝓝[>] 0) (𝓝 x) := by
    have h := (path_derivative x v).continuousAt.tendsto
    rw [path_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',he⟩ := exists_seq_forall_of_frequently
    (hz.and (ht.eventually hb)).frequently
  let Y := path x v ∘ t
  have hY : Tendsto Y atTop (𝓝 x) := ht.comp ht'
  have hc := weight_continuous (hb.mono fun _ h => h.adm.match_weights)
  have hy := tendsto_pi_nhds.mp hY
  refine ⟨{ W := physicalWeights n ∘ Y
            B := V ∘ Y
            A := paramsAt (physicalWeights n) ∘ Y
            t := t
            μ := fun k => r (Y k) (f none)
            f := p
            price := fun k i => 2*((t k)⁻¹ * (allGaps r f (Y k) i - allGaps r f x i))
            orth := fun k => (he k).2.orth
            pos := fun k => (he k).1
            lim := ht'.mono_right nhdsWithin_le_nhds
            weights := ⟨hc.u.tendsto.comp hY,hc.v.tendsto.comp hY,hc.w₃.tendsto.comp hY,
              hc.w₄.tendsto.comp hY,hc.b.tendsto.comp hY⟩
            basis := hb.self_of_nhds.analytic.continuousAt.tendsto.comp hY
            start := rfl
            diag := fun k => price_diagonal hf (he k).2 (he k).1
            a₂ := hy 3
            a₁ := hy 4
            u := hy 5
            v := hy 6
            z := hy 7
            prices := fun i => (hs i).comp ht'
            select := hp }⟩

/-- All linear prices are free in the first eight-label score (9.7). -/
def EightTransfer (M R : GapArray) (p : LengthVector) : Prop :=
  ∀ η : ℝ, 0 < η → η < 8 →
    Transfer FaceModel η (replaceDiag (fun i => p i * M i i) M) (offDiag R)

/-- Proposition 9.1 in actual physical coordinates. No sign, number-theoretic
or genericity hypothesis on the coefficients is needed at this stage. -/
theorem proposition_9_1_physical (hf : Function.Injective f)
    (hr : AnalyticAt ℝ r x) (hd : Function.Injective (fderiv ℝ (selected r f) x))
    (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y) (hs : AppendixA.Separated (r x))
    (ho : StrictLeast (r x) (f none)) {H : ℝ} (hH : 0 < H) (p : LengthVector)
    (hw : ∀ w : List (Labels f), Word.cost (allGaps r f x) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i)) :
    EightTransfer (arrayM (physicalWeights n) V f x) (arrayR (physicalWeights n) V f x) p := by
  let e := pick (Unused f)
  let a := paramsAt (physicalWeights n) x
  let K := realKernel (physicalWeights n x) (V x) hb.self_of_nhds.orth (allSites hf) a
  have hc (i) : 0 < allGaps r f x i := by
    rcases i with i|i
    · exact selected_pos hf ho i
    · exact other_pos ho i
  have top (i) : (p i : ℝ) * allGaps r f x (e i) = H := by
    rw [← Word.cost_replicate]
    exact (hw _).mpr ⟨i,rfl⟩
  have hp (i) : 0 < p i := by
    by_contra! h
    have ht := top i
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at ht
    exact hH.ne ht

  have hv : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → Shift.Deformation (allGaps r f x) κ K
      (Set.range e) := by
    intro κ hk hu
    exact Shift.deformation_of_motion hb.self_of_nhds.adm.admissible_weights
      hb.self_of_nhds.orth hk hu (physical_motion hf hr hd hb)
  have eqM : eightM K e = arrayM (physicalWeights n) V f x := by
    funext i k
    exact realM (physicalWeights n x) (V x) hb.self_of_nhds.orth (allSites hf) a e i k
  have eqR : eightR K e = arrayR (physicalWeights n) V f x := by
    funext i k
    exact realR (physicalWeights n x) (V x) hb.self_of_nhds.orth (allSites hf) a e i k
  rw [← eqM,← eqR]
  intro η hη _
  exact proposition_9_1_affine hc (gap_separated hf hs) K e hv p hp hH top
    (fun w => (hw w).mp) hη

theorem SelectedPoint.transfer (hf : Function.Injective f)
    {k N : ℕ} {C H : ℝ} {p : LengthVector} (h : SelectedPoint r V f x k N C H p) :
    EightTransfer (arrayM (physicalWeights n) V f x) (arrayR (physicalWeights n) V f x) p := by
  apply proposition_9_1_physical hf h.roots h.rank (h.physical.mono fun _ hh => hh.1)
    h.physical.self_of_nhds.2.2.1 h.least h.arithmetic.threshold
  rw [allGaps,h.gaps]
  exact h.arithmetic.powers

end Physical
end SynchronousBinary.Tsirelson.Threshold
