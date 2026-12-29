import SynchronousBinary.TracialSequenceTrace
import SynchronousBinary.TracialGNSPositiveNormality
import SynchronousBinary.VonNeumannCStarOrder
import Mathlib.Analysis.CStarAlgebra.lpSpace

import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
/-! Varying finite tracial algebras, their bounded sections and the Hilbert
space representation of the quotient by sequences null in trace norm.
Together with amplification and the source class these are the independent
definitions for Theorem 5.1. All comparison lemmas live downstream. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter TracialGNS TracialUltrapower
open scoped ComplexOrder ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

universe u

/-- A concrete von Neumann algebra with a tracial state. We need no
faithfulness assumption on the individual coordinates. -/
structure Space where
  H : Type u
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [closed : CompleteSpace H]
  M : VonNeumannAlgebra H
  tr : M.toStarSubalgebra →ₚ[ℂ] ℂ
  one : tr 1 = 1
  cyc : ∀ a b, tr (a*b) = tr (b*a)

attribute [instance] Space.normed Space.inner Space.closed

abbrev Space.Alg (X : Space) := X.M.toStarSubalgebra

instance (X : Space) : Nontrivial X.Alg :=
  ⟨0,1,fun h => zero_ne_one ((map_zero X.tr).symm.trans ((congrArg X.tr h).trans X.one))⟩

variable (X : ℕ → Space.{u})

/-- The C-star product consists exactly of uniformly bounded sections. -/
def Sections : Type u := lp (fun n => (X n).Alg) ∞

instance : CStarAlgebra (Sections X) := by
  let : CStarAlgebra (lp (fun n => (X n).Alg) ∞) := {}
  exact inferInstanceAs (CStarAlgebra (lp (fun n => (X n).Alg) ∞))

instance : PartialOrder (Sections X) := CStarAlgebra.spectralOrder _
instance : StarOrderedRing (Sections X) := CStarAlgebra.spectralOrderedRing _

instance : CoeFun (Sections X) (fun _ => ∀ n, (X n).Alg) where
  coe a := (show lp (fun n => (X n).Alg) ∞ from a)

theorem bound (a : Sections X) (n : ℕ) : ‖a n‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a n

def bounded (f : ∀ n, (X n).Alg) (K : ℝ) (h : ∀ n, ‖f n‖ ≤ K) : Sections X :=
  (show lp (fun n => (X n).Alg) ∞ from ⟨f,memℓp_infty <| by
    exact ⟨K,by rintro _ ⟨n,rfl⟩; exact h n⟩⟩)

def eval (n : ℕ) : Sections X →⋆ₐ[ℂ] (X n).Alg where
  toFun x := x n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

theorem ext (a b : Sections X) (h : ∀ n, a n = b n) : a = b :=
  Subtype.ext (funext h)

variable (U : Ultrafilter ℕ)

private def val (a : Sections X) : ℂ :=
  limUnder (U : Filter ℕ) (fun n => (X n).tr (a n))

private theorem val_tendsto (a : Sections X) :
    Tendsto (fun n => (X n).tr (a n)) (U : Filter ℕ) (𝓝 (val X U a)) := by
  apply tendsto_nhds_limUnder
  let f := fun n => (X n).tr (a n)
  have hbound (n : ℕ) : f n ∈ Metric.closedBall (0 : ℂ) ‖a‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (norm_trace_le_traceTwoNorm (X n).tr (X n).one (a n)).trans
        ((traceTwoNorm_le (X n).tr (X n).one _).trans (bound X a n))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (by
      change ∀ᶠ n in (U : Filter ℕ), f n ∈ Metric.closedBall (0 : ℂ) ‖a‖
      exact Eventually.of_forall hbound))
  exact ⟨z,hz⟩

private def linearTrace : Sections X →ₗ[ℂ] ℂ where
  toFun := val X U
  map_add' a b := by
    apply tendsto_nhds_unique (val_tendsto X U (a+b))
    change Tendsto (fun n => (X n).tr (a n + b n)) _ _
    simpa only [map_add] using (val_tendsto X U a).add (val_tendsto X U b)
  map_smul' z a := by
    apply tendsto_nhds_unique (val_tendsto X U (z • a))
    change Tendsto (fun n => (X n).tr (z • a n)) _ _
    simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (val_tendsto X U a).const_mul z

def state : Sections X →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (linearTrace X U) (by
  intro a ha
  apply ge_of_tendsto' (val_tendsto X U a)
  intro n
  apply (X n).tr.map_nonneg
  have h := star_mul_self_nonneg (eval X n (CFC.sqrt a))
  rwa [← map_star, ← map_mul, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ ha] at h)

lemma state_cyc (a b : Sections X) : state X U (a*b) = state X U (b*a) := by
  apply tendsto_nhds_unique (val_tendsto X U (a*b))
  exact (val_tendsto X U (b*a)).congr (fun n => (X n).cyc (b n) (a n))

lemma state_one : state X U 1 = 1 := by
  apply tendsto_nhds_unique (val_tendsto X U 1)
  exact tendsto_const_nhds.congr (fun n => (X n).one.symm)

theorem state_tendsto (a : Sections X) :
    Tendsto (fun n => (X n).tr (a n)) (U : Filter ℕ) (𝓝 (state X U a)) :=
  val_tendsto X U a

/-- The GNS von Neumann algebra of the tracial ultralimit. -/
def product : Space.{u} where
  H := (state X U).GNS
  M := vonNeumannAlgebra (state X U) (state_cyc X U)
  tr := vonNeumannTrace (state X U) (state_cyc X U)
  one := (vonNeumannTrace_one _ _).trans (state_one X U)
  cyc := vonNeumannTrace_cyclic _ _


namespace Space
open MatrixSpectral
variable (X : Space) (k : ℕ)

def ampTrace : (HilbertMatrix.amplification (I := Fin k) X.M).toStarSubalgebra →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((k : ℂ)⁻¹ •
    (representedTrace (HilbertMatrix.amplificationEquiv X.M) X.tr).toLinearMap) (by
      intro b hb
      exact mul_nonneg (by positivity : 0 ≤ (k : ℂ)⁻¹)
        ((representedTrace _ X.tr).map_nonneg hb))

/-- Concrete matrix amplification with the normalized trace. -/
def amp (hk : 0 < k) : Space where
  H := HilbertMatrix.Space (Fin k) X.H
  M := HilbertMatrix.amplification X.M
  tr := X.ampTrace k
  one := by
    have h := (representedTrace_properties
      (HilbertMatrix.amplificationEquiv (I := Fin k) X.M) X.tr X.one X.cyc).1
    change (k : ℂ)⁻¹ * representedTrace (HilbertMatrix.amplificationEquiv (I := Fin k) X.M) X.tr 1 = 1
    rw [h,Fintype.card_fin,inv_mul_cancel₀ (by exact_mod_cast hk.ne')]
  cyc := by
    intro a b
    exact congrArg ((k : ℂ)⁻¹ * ·) ((representedTrace_properties
      (HilbertMatrix.amplificationEquiv (I := Fin k) X.M) X.tr X.one X.cyc).2 a b)

end Space

/-- A trace-preserving unital star homomorphism, necessarily injective
whenever the source trace is faithful. -/
def Maps (X Y : Space) : Prop :=
  ∃ f : X.Alg →⋆ₐ[ℂ] Y.Alg, ∀ a, Y.tr (f a) = X.tr a

/-- The tracial model Y has a trace-preserving representation in an
ultraproduct of amplifications of X. -/
def InClass (X : Space) (Y : Space) : Prop :=
  ∃ (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    Maps Y (product (fun n => X.amp (k n) (hk n)) U)

end SynchronousBinary.Tsirelson.Restricted
