import SynchronousBinary.Tsirelson.Band
import SynchronousBinary.Tsirelson.Threshold
import SynchronousBinary.NormalTracialMomentDefinitions
import SynchronousBinary.MatrixUltraproductMomentCharacterization
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Data.List.Sort

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open scoped ComplexOrder CStarAlgebra CompactlySupported
open VonNeumannOrder MeasureTheory MatrixAnalysis

/-! Proposition 15.2 for actual four-projection systems. The spectral
probability measure comes from the continuous calculus on the sum. -/

abbrev System := Σ m : Moments (Fin 4), NormalTracialRealization m

def sumOp (z : System) : z.2.algebra.toStarSubalgebra := ∑ i, z.2.projections i

theorem sum_nonneg (z : System) : 0 ≤ sumOp z :=
  Finset.sum_nonneg (fun i _ => (z.2.isProjection i).nonneg)

theorem sum_spectrum (z : System) : spectrum ℝ (sumOp z) ⊆ Set.Icc (0:ℝ) 4 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg (sum_nonneg z) hx,?_⟩
  apply (le_algebraMap_iff_spectrum_le (R := ℝ) (sum_nonneg z).isSelfAdjoint).mp _ x hx
  have hs : sumOp z ≤ ∑ _ : Fin 4, (1 : z.2.algebra.toStarSubalgebra) :=
    Finset.sum_le_sum fun i _ => (z.2.isProjection i).le_one
  simpa [map_ofNat] using hs

def calculus (z : System) : C(Interval,ℝ) →⋆ₐ[ℝ] z.2.algebra.toStarSubalgebra :=
  cfcHomSuperset (sum_nonneg z).isSelfAdjoint (sum_spectrum z)

theorem calculus_mono (z : System) {f g : C(Interval,ℝ)} (h : f ≤ g) :
    calculus z f ≤ calculus z g := by
  unfold calculus cfcHomSuperset
  apply cfcHom_mono
  exact fun x => h ⟨x.val,sum_spectrum z x.property⟩

def compactState (z : System) : C_c(Interval,ℝ) →ₚ[ℝ] ℝ where
  toFun f := (z.2.trace (calculus z f.toContinuousMap)).re
  map_add' f g := by
    change (z.2.trace (calculus z (f.toContinuousMap + g.toContinuousMap))).re = _
    rw [map_add,map_add,Complex.add_re]
  map_smul' a f := by
    change (z.2.trace (calculus z (a • f.toContinuousMap))).re = a * _
    rw [map_smul, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  monotone' f g h := (Complex.le_def.mp (z.2.trace.monotone
    (calculus_mono z (show f.toContinuousMap ≤ g.toContinuousMap from h)))).1

def law (z : System) := RealRMK.rieszMeasure (compactState z)

instance law_finite (z : System) : IsFiniteMeasure (law z) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (compactState z)))

theorem law_integral (z : System) (f : C(Interval,ℝ)) :
    (∫ x, f x ∂law z) = (z.2.trace (calculus z f)).re :=
  RealRMK.integral_rieszMeasure (compactState z)
    (⟨f,HasCompactSupport.of_compactSpace _⟩ : C_c(Interval,ℝ))

instance law_probability (z : System) : IsProbabilityMeasure (law z) := by
  constructor
  have h := law_integral z (1 : C(Interval,ℝ))
  rw [map_one,z.2.normalized] at h
  have he : (law z).real Set.univ = 1 := by simpa using h
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one]
    using congrArg ENNReal.ofReal he

theorem law_cfc (z : System) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (x:ℝ) ∂law z) = (z.2.trace (cfc f (sumOp z))).re := by
  rw [cfc_apply _ _ (sum_nonneg z).isSelfAdjoint hf.continuousOn]
  exact law_integral z ⟨_,hf.comp continuous_subtype_val⟩

theorem law_power (z : System) (k : ℕ) :
    (∫ x, (x:ℝ)^k ∂law z) = (z.2.trace ((sumOp z)^k)).re := by
  rw [law_cfc z (f := fun x : ℝ => x^k) (by fun_prop), cfc_pow_id _ _ (sum_nonneg z).isSelfAdjoint]

theorem law_hinge (z : System) (y : ℝ) :
    (∫ x, hinge y x ∂law z) = (z.2.trace (sumOp z - y • (1 : z.2.algebra.toStarSubalgebra))⁺).re := by
  rw [Threshold.shifted_positive_eq (sumOp z) (sum_nonneg z).isSelfAdjoint]
  exact law_cfc z (f := fun t : ℝ => (t-y)⁺) (by fun_prop)

/-- An actual trace-preserving star isomorphism to a full-matrix tracial
ultraproduct. This test does not assert a moment approximation. -/
def matrixLimits : Set System := {z | ∃ (d : ℕ → ℕ) (hd : ∀ i, 0 < d i)
    (F : MatrixTracialQuotient d (Filter.hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] z.2.algebra.toStarSubalgebra),
    ∀ x, z.2.trace (F x) = matrixUltratrace d hd (Filter.hyperfilter ℕ) x}


def cost (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (z : System) : ℝ :=
  (∑ i, ∑ j, C i j * (z.2.trace (z.2.projections i * z.2.projections j)).re) +
  ∑ i, b i * (z.2.trace (z.2.projections i)).re

def interaction (C : Moments (Fin 4)) (b : Fin 4 → ℝ) {n : ℕ} (γ L : ℝ) (f : Fin n → ℝ)
    (z : System) (U : Fin n → z.2.algebra.toStarSubalgebra) : ℝ :=
  cost C b z + (L/4-1) * (z.2.trace (sumOp z ^ 2)).re +
    Threshold.auxiliary z.2.trace (sumOp z) (2*γ) f U

/-- Formula (15.3) after discarding the filler group. The individual
coefficients f can be completely arbitrary. -/
def InteractionTransfer (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (t : System) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (γ L : ℝ), 0 < γ → γ < 1 → 20 < L →
  ∀ (f : Fin n → ℝ) (U : Fin n → t.2.algebra.toStarSubalgebra), (∀ i, IsStarProjection (U i)) →
  ∃ w ∈ matrixLimits, ∃ V : Fin n → w.2.algebra.toStarSubalgebra,
    (∀ i, IsStarProjection (V i)) ∧ interaction C b γ L f w V ≤ interaction C b γ L f t U

private theorem sorted_list (ys : List ℝ) :
    ∃ (n : ℕ) (y : Fin n → ℝ), 0 < n ∧ Monotone y ∧
      ∀ z : System, (∫ x, total ys x ∂law z) =
        ∑ i, (z.2.trace (sumOp z - y i • (1 : z.2.algebra.toStarSubalgebra))⁺).re := by
  classical
  let rel := fun a b : ℝ => decide (a ≤ b)
  let l := (4 :: ys).mergeSort rel
  have hsort : l.Pairwise (· ≤ ·) := by
    have ht : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by
      simp only [rel,decide_eq_true_eq]
      exact fun _ _ _ h h' => le_trans h h'
    have hu : ∀ a b, (rel a b || rel b a) = true := by
      simp only [rel,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total
    simpa only [rel,decide_eq_true_eq,l] using List.pairwise_mergeSort ht hu (4 :: ys)
  have hp : l.Perm (4 :: ys) := List.mergeSort_perm _ _
  refine ⟨l.length,l.get,by rw [hp.length_eq]; simp,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with e|h
    · rw [e]
    · exact List.pairwise_iff_get.mp hsort i j h
  · intro z
    let f := fun y : ℝ => ∫ x, hinge y x ∂law z
    have h4 : f 4 = 0 := by
      have h0 : hinge 4 = fun _ => 0 := by
        funext x
        exact max_eq_right (sub_nonpos.mpr x.property.2)
      simp [f,h0]
    have he : (l.map f).sum = (ys.map f).sum := by
      rw [(hp.map f).sum_eq,List.map_cons,List.sum_cons,h4,zero_add]
    rw [integral_total]
    change (ys.map f).sum = _
    rw [← he]
    calc
      _ = (List.ofFn (f ∘ l.get)).sum := by rw [← List.map_ofFn,List.ofFn_get]
      _ = _ := by
        rw [List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => law_hinge z (l.get i)

theorem transfer_of_interaction {C : Moments (Fin 4)} {b : Fin 4 → ℝ} {t : System}
    (h : InteractionTransfer C b t) : ThresholdTransfer law (cost C b) matrixLimits t := by
  intro γ L hγ hγ' hL ys
  obtain ⟨n,y,hn,hy,he⟩ := sorted_list ys
  let f := fun i : Fin n => 2*γ * (y i + i.val)
  have hf (i : Fin n) : f i - 2*γ * i.val = 2*γ * y i := by unfold f; ring
  have ha : 0 ≤ 2*γ := by positivity
  obtain ⟨U,hU,heq⟩ := (Threshold.multiple_threshold_minimum t.2.algebra t.2.trace
    t.2.cyclic (sumOp t) (sum_nonneg t).isSelfAdjoint ha f y hf hy).1
  obtain ⟨w,hw,V,hV,hle⟩ := h n hn γ L hγ hγ' hL f U hU
  have haux := Threshold.penalty_le_auxiliary w.2.trace w.2.cyclic (sumOp w)
    (sum_nonneg w).isSelfAdjoint ha f y hf V hV
  refine ⟨w,hw,?_⟩
  rw [law_power,law_power,he,he]
  unfold interaction at hle
  rw [heq] at hle
  unfold Threshold.penalty at haux hle
  linarith

theorem prescribe_four (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (t : System)
    (h : InteractionTransfer C b t)
    (hc : IsCompact (graph law (cost C b) matrixLimits))
    (hv : Convex ℝ (graph law (cost C b) matrixLimits)) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost C b w ≤ cost C b t := by
  obtain ⟨w,hw,he,hcost⟩ := prescribe_law law (cost C b) matrixLimits t
    (transfer_of_interaction h) hc hv
  refine ⟨w,hw,he,fun k => ?_,hcost⟩
  rw [← law_power,← law_power,he]

end SynchronousBinary.Tsirelson.Band
