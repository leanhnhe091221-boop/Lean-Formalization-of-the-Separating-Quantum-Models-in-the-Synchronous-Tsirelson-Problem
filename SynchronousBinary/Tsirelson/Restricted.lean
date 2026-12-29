import SynchronousBinary.Tsirelson.RestrictedLift
import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
import SynchronousBinary.MatrixMomentTopology

/-! §4.2. Testing all finite amplifications is equivalent to testing the
tracial ultraproducts of all sequences of amplifications. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter MatrixSpectral
open Amplify (Block)
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Space

def Test (X : Space) (m : ℕ) : Prop :=
  ∀ p : Fin m → X.Alg, (∀ i, IsStarProjection (p i)) →
    MatrixApproximable (fun i j => (X.tr (p i * p j)).re)

theorem Test.of_map {X Y : Space} {m : ℕ} (h : Y.Test m)
    (φ : X.Alg →⋆ₐ[ℂ] Y.Alg) (hφ : ∀ a, Y.tr (φ a) = X.tr a) : X.Test m := by
  intro p hp
  simpa only [← map_mul,hφ] using h (fun i => φ (p i)) (fun i => (hp i).map φ)

variable (X : Space) (k : ℕ)

def matrixEquiv (hk : 0 < k) : Block k X.Alg ≃⋆ₐ[ℂ] (X.amp k hk).Alg :=
  HilbertMatrix.amplificationEquiv X.M

theorem matrix_trace (hk : 0 < k) (p : Block k X.Alg) :
    (X.amp k hk).tr (X.matrixEquiv k hk p) = (∑ i, X.tr (p i i)) / k := by
  change (k : ℂ)⁻¹ * representedTrace (HilbertMatrix.amplificationEquiv X.M) X.tr
    (HilbertMatrix.amplificationEquiv X.M p) = _
  rw [representedTrace_map, div_eq_mul_inv, mul_comm]

theorem test_iff (m : ℕ) : AmplificationTest X.tr m ↔ ∀ k hk, (X.amp k hk).Test m := by
  constructor
  · intro h k hk p hp
    let E := X.matrixEquiv k hk
    have he (i j : Fin m) :
        (X.amp k hk).tr (p i * p j) = (∑ l, X.tr ((E.symm (p i) * E.symm (p j)) l l)) / k := by
      rw [← matrix_trace X k hk,map_mul (X.matrixEquiv k hk)]
      exact congrArg _ (congrArg₂ (· * ·) (E.apply_symm_apply _).symm (E.apply_symm_apply _).symm)
    simp only [he]
    exact h k hk (fun i => E.symm (p i)) (fun i => (hp i).map E.symm.toStarAlgHom)
  · intro h k hk p hp
    simpa only [← map_mul,matrix_trace] using
      h k hk (fun i => X.matrixEquiv k hk (p i))
        (fun i => (hp i).map (X.matrixEquiv k hk).toStarAlgHom)

end Space

theorem product_test (X : ℕ → Space) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {m : ℕ} (h : ∀ n, (X n).Test m) : (product X U).Test m := by
  intro p hp
  choose q hq hproj using fun i => lift_projection X U hU (p i) (hp i)
  let f : ℕ → Moments (Fin m) := fun n i j => ((X n).tr (q i n * q j n)).re
  have hf : Tendsto f (U : Filter ℕ) (𝓝 (fun i j => ((product X U).tr (p i * p j)).re)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    have t := trace_tendsto X U (q i * q j)
    rw [map_mul,hq,hq] at t
    exact Complex.continuous_re.continuousAt.tendsto.comp t
  exact matrixApproximable_isClosed.mem_of_tendsto hf
    (Eventually.of_forall fun n => h n (fun i => q i n) (fun i => hproj i n))

def constant (X : Space) : X.Alg →⋆ₐ[ℂ] Sections (fun _ => X) where
  toFun x := bounded _ (fun _ => x) ‖x‖ (fun _ => le_rfl)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

theorem constant_trace (X : Space) (U : Ultrafilter ℕ) (a : X.Alg) :
    (product (fun _ => X) U).tr (mk _ U (constant X a)) = X.tr a :=
  tendsto_nhds_unique (trace_tendsto _ U (constant X a)) tendsto_const_nhds

/-- All tuples in all tracial ultraproducts of amplifications of X. -/
def Test (X : Space) (m : ℕ) : Prop :=
  ∀ (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    (product (fun n => X.amp (k n) (hk n)) U).Test m

/-- The projection test in the restricted class is exactly the finite
amplification test. Constant sequences prove one direction, simultaneous
lifting of projections and closedness of matrix approximation the other. -/
theorem test_iff_amplificationTest (X : Space) (m : ℕ) :
    Test X m ↔ AmplificationTest X.tr m := by
  rw [X.test_iff]
  constructor
  · intro h k hk
    let Y := X.amp k hk
    exact (h (fun _ => k) (fun _ => hk) (hyperfilter ℕ) Nat.hyperfilter_le_atTop).of_map
      ((mk _ (hyperfilter ℕ)).comp (constant Y)) (constant_trace Y _)
  · intro h k hk U hU
    exact product_test _ U hU (fun n => h (k n) (hk n))

end SynchronousBinary.Tsirelson.Restricted
