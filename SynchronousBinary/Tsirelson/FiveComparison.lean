import SynchronousBinary.Tsirelson.FiveValues
import SynchronousBinary.Tsirelson.EmbeddingScore

/-! Passing from the factor comparison to both of the variational models of §5.
For the unrestricted class use an extreme minimizing trace. For a relative
class preserve the given trace and embed into a factor in the very same class. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Five
open Restricted Filter MatrixAnalysis VonNeumannFactor
open scoped ComplexOrder CStarAlgebra Topology

def system (X : Space.{0}) (hn : Normal X) (P : Fin 4 → X.Alg)
    (hp : ∀ i, IsStarProjection (P i)) : Band.System :=
  ⟨fun i j => (X.tr (P i * P j)).re,
    ⟨X.H,X.M,X.tr,X.one,X.cyc,hn.1,hn.2,
      mul_star_eq_one_of_faithful_trace X.tr.toLinearMap.toAddMonoidHom X.cyc hn.1,
      P,hp,fun _ _ => rfl⟩⟩

variable {n : ℕ} {S : Source} {C : Moments (Fin 4)} {b : Fin 4 → ℝ} {a : ℝ} {y : Fin n → ℝ}

lemma objective_eq (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)
    (X : Space.{0}) (P : Fin 4 → X.Alg) :
    objective C b a y X P = Threshold.thresholdScore X.tr C b a y P := by
  rw [objective,Threshold.thresholdScore,Threshold.baseScore,Threshold.penalty,neg_mul,sub_eq_add_neg]

lemma matrix_value (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)
    {z : Band.System} (hz : z ∈ Band.matrixLimits) :
    Threshold.thresholdScore z.2.trace C b a y z.2.projections ∈ values matrixProducts C b a y := by
  obtain ⟨d,hd,f,hf⟩ := hz
  exact ⟨space z.2,⟨d,hd,hyperfilter ℕ,Nat.hyperfilter_le_atTop,f,hf⟩,
    ⟨z.2.faithful,z.2.normal⟩,z.2.projections,z.2.isProjection,objective_eq _ _ _ _ _ _⟩

lemma from_factor (h : Threshold.SpectralTransferFive n C b a y)
    {F X : Space.{0}} (hf : IsFactor F.M) (ht : Tests (InClass F))
    (hx : InClass F X) (P : Fin 4 → X.Alg) (hp : ∀ i, IsStarProjection (P i)) :
    ∃ w ∈ values matrixProducts C b a y, w ≤ Threshold.thresholdScore X.tr C b a y P := by
  obtain ⟨Y,hy,hY,faith,normal,φ,hφ⟩ := hx.factor_extension hf
  let z := system Y ⟨faith,normal⟩ (fun i => φ (P i)) (fun i => (hp i).map φ)
  have ready : Ready (space z.2) := .inr ⟨F,hf,ht,hy⟩
  obtain ⟨w,hw,he⟩ := h z hY ready
  refine ⟨_,matrix_value _ _ _ _ hw,he.trans_eq ?_⟩
  change Threshold.thresholdScore Y.tr C b a y (fun i => φ (P i)) = _
  rw [← Threshold.threshold_eval,← Threshold.threshold_eval,
    Threshold.thresholdElement_map C b a y P hp φ,hφ]

theorem compare (hS : Allowed S) (ht : Tests S)
    (h : Threshold.SpectralTransferFive n C b a y) :
    ∀ z ∈ values S C b a y, ∃ w ∈ values matrixProducts C b a y, w ≤ z := by
  rintro _ ⟨X,hx,hn,P,hp,rfl⟩
  rw [objective_eq]
  rcases hS with rfl | ⟨F,_,hf,rfl⟩
  · obtain ⟨w,hw,he⟩ := h.of_ready (fun _ _ hF => Ready.of_all ht hF) (system X hn P hp)
    exact ⟨_,matrix_value _ _ _ _ hw,he⟩
  exact from_factor h hf ht hx P hp

/-- The physical input is discharged by the full-rank chart construction
in `FiveThreshold`. All six sites may be chosen independently. -/
theorem transfer (phys : Threshold.Physical.PhysicalInputFive) (hS : Allowed S) (ht : Tests S)
    (hn : 1 ≤ n) (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (b : Fin 4 → ℝ) (a c L : ℝ)
    (hp : slope A B D x g d 0 = -a)
    (hc : slope A B D x g d 1 - 2 * slope A B D x g d 0 = c)
    (ha : 0 < a) (hy : Monotone (thresholds n a (b 0) L c)) :
    ∀ z ∈ values S (coeff A B D x g d) b a (thresholds n a (b 0) L c),
    ∃ w ∈ values matrixProducts (coeff A B D x g d) b a (thresholds n a (b 0) L c), w ≤ z := by
  have h : Threshold.SpectralTransferFive n (coeff A B D x g d) b a (thresholds n a (b 0) L c) :=
    Threshold.proposition_11_2_five phys hn A B D x g d hx hg hd
      (coeff A B D x g d) b a c L (fun _ _ => rfl) hp
      (by change slope A B D x g d 1 - 2 * (-a) = c; rwa [hp] at hc) ha hy
  exact compare hS ht h

end SynchronousBinary.Tsirelson.Five
