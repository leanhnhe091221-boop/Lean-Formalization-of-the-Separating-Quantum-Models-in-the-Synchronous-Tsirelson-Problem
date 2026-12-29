import SynchronousBinary.Tsirelson.RestrictedMaps
import Mathlib.Data.Nat.Pairing

/-! A second ultraproduct of restricted models can be indexed by a single
copy of the naturals using the ordered product ultrafilter. The construction
works with different inner ultrafilters. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter MatrixAnalysis
open scoped ComplexOrder Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

namespace Iterated

variable (X : ℕ → ℕ → Space) (V : ℕ → Ultrafilter ℕ) (U : Ultrafilter ℕ)

def flatU : Ultrafilter ℕ :=
  (U.bind fun n => (V n).map (Prod.mk n)).map Nat.pairEquiv

theorem flatU_free (hU : (U : Filter ℕ) ≤ atTop) : (flatU V U : Filter ℕ) ≤ atTop := by
  change Tendsto id (flatU V U : Filter ℕ) atTop
  refine tendsto_atTop.mpr (fun k => ?_)
  change ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (V i : Filter ℕ), k ≤ Nat.pair i j
  filter_upwards [hU (eventually_ge_atTop k)] with i hi
  exact .of_forall (fun j => hi.trans (Nat.left_le_pair i j))

theorem flatU_tendsto (f : ℕ × ℕ → ℂ) (g : ℕ → ℂ) (z : ℂ)
    (h : ∀ i, Tendsto (fun j => f (i,j)) (V i : Filter ℕ) (𝓝 (g i)))
    (hz : Tendsto g (U : Filter ℕ) (𝓝 z)) :
    Tendsto (fun n => f n.unpair) (flatU V U : Filter ℕ) (𝓝 z) := by
  intro s hs
  obtain ⟨v,vs,ov,zv⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (V i : Filter ℕ), f (Nat.unpair (Nat.pair i j)) ∈ s
  filter_upwards [hz.eventually (ov.mem_nhds zv)] with i hi
  filter_upwards [(h i).eventually (ov.mem_nhds hi)] with j hj
  rw [Nat.unpair_pair]
  exact vs hj

abbrev flat (n : ℕ) := X n.unpair.1 n.unpair.2
abbrev innerProduct (i : ℕ) := product (X i) (V i)

instance (Y : ℕ → Space) : Nontrivial (Sections Y) :=
  ⟨0,1,fun h => zero_ne_one ((map_zero (eval Y 0)).symm.trans
    ((congrArg (eval Y 0) h).trans (map_one _)))⟩

abbrev Grid := lp (fun i => Sections (X i)) ∞

scoped instance : CStarAlgebra (Grid X) := {}

def reindex : Grid X →⋆ₐ[ℂ] Sections (flat X) where
  toFun a := bounded _ (fun n => a n.unpair.1 n.unpair.2) ‖a‖
    (fun n => (bound _ _ n.unpair.2).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a _))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

def rows : Grid X →⋆ₐ[ℂ] Sections (innerProduct X V) where
  toFun a := bounded _ (fun n => mk (X n) (V n) (a n)) ‖a‖
    (fun n => (NonUnitalStarAlgHom.norm_apply_le (mk (X n) (V n)) _).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero a n))
  map_zero' := ext _ _ _ (fun n => map_zero (mk (X n) (V n)))
  map_one' := ext _ _ _ (fun n => map_one (mk (X n) (V n)))
  map_add' a b := ext _ _ _ (fun n => map_add (mk (X n) (V n)) (a n) (b n))
  map_mul' a b := ext _ _ _ (fun n => map_mul (mk (X n) (V n)) (a n) (b n))
  map_star' a := ext _ _ _ (fun n => map_star (mk (X n) (V n)) (a n))
  commutes' z := ext _ _ _ (fun n => (mk (X n) (V n)).commutes z)

theorem rows_surjective (hV : ∀ i, (V i : Filter ℕ) ≤ atTop) : Function.Surjective (rows X V) := by
  intro b
  choose a ha using fun i => surjective (X i) (V i) (hV i) (b i)
  choose c hc he using fun i => exists_cstar_norm_lift (mk (X i) (V i)) (a i)
    ‖b‖ (norm_nonneg _) (by rw [ha]; exact bound _ b i)
  let w : Grid X := ⟨c,memℓp_infty ⟨2*‖b‖,by rintro _ ⟨i,rfl⟩; exact hc i⟩⟩
  exact ⟨w,ext _ _ _ (fun i => (he i).trans (ha i))⟩

theorem flatten (hV : ∀ i, (V i : Filter ℕ) ≤ atTop) (hU : (U : Filter ℕ) ≤ atTop) :
    Maps (product (innerProduct X V) U) (product (flat X) (flatU V U)) := by
  apply Maps.descend ((mk _ U).comp (rows X V)) ((mk _ (flatU V U)).comp (reindex X))
    ((surjective _ U hU).comp (rows_surjective X V hV)) (faithful _ _)
  intro a
  exact tendsto_nhds_unique (trace_tendsto _ (flatU V U) (reindex X a))
    (flatU_tendsto V U (fun ij => (X ij.1 ij.2).tr (a ij.1 ij.2)) _ _
      (fun i => trace_tendsto _ (V i) (a i)) (trace_tendsto _ U (rows X V a)))

end Iterated

end SynchronousBinary.Tsirelson.Restricted
