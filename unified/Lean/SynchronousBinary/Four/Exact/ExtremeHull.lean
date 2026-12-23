import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite convex combinations of extreme points

The last paragraph of Section 4 uses the finite-dimensional version of
Minkowski's theorem. A closure would be insufficient for this application.

At x consider all directions in which we can move a positive distance
both ways while remaining in the convex set. They form a vector space.
At either endpoint of a maximal chord through x this space is strictly
smaller. Induction on its dimension gives a finite decomposition.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Set Module Topology

namespace Chord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} {x y z u v : E}

private def Step (s : Set E) (x u : E) : Prop :=
  ∃ a : ℝ, 0 < a ∧ x + a • u ∈ s

private lemma balance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = 1 ∧ p * a = q * b := by
  have h := add_pos ha hb
  refine ⟨b / (a+b), a / (a+b), by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, add_comm b, div_self h.ne']
  · ring

private lemma Step.add (hu : Step s x u) (hv : Step s x v) (hc : Convex ℝ s) :
    Step s x (u + v) := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  obtain ⟨p,q,hp,hq,hs,he⟩ := balance ha hb
  refine ⟨p*a, mul_pos hp ha, ?_⟩
  have h := hc hu hv hp.le hq.le hs
  have heq : p • (x + a • u) + q • (x + b • v) =
      (p+q) • x + ((p*a) • u + (q*b) • v) := by module
  rwa [heq,hs,one_smul,← he,← smul_add] at h

private lemma Step.pos_smul (h : Step s x u) {c : ℝ} (hc : 0 < c) : Step s x (c • u) := by
  obtain ⟨a,ha,hu⟩ := h
  refine ⟨a / c, div_pos ha hc, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

private lemma step_zero (hx : x ∈ s) : Step s x 0 :=
  ⟨1,one_pos,by simpa⟩

private def directions (hc : Convex ℝ s) (hx : x ∈ s) : Submodule ℝ E where
  carrier := {u | Step s x u ∧ Step s x (-u)}
  zero_mem' := ⟨step_zero hx, by rw [neg_zero]; exact step_zero hx⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨hu.add hv hc, by rw [neg_add]; exact hu'.add hv' hc⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    rcases lt_trichotomy c 0 with h | rfl | h
    · have h' := neg_pos.mpr h
      exact ⟨by simpa using hu'.pos_smul h', by simpa using hu.pos_smul h'⟩
    · simp only [zero_smul, mem_ofPred, neg_zero]
      exact ⟨step_zero hx,step_zero hx⟩
    · exact ⟨hu.pos_smul h, by simpa using hu'.pos_smul h⟩

private lemma Step.transfer (hu : Step s y u) (hc : Convex ℝ s) (hz : z ∈ s)
    (hxy : x ∈ openSegment ℝ y z) : Step s x u := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨p,q,hp,hq,hs,rfl⟩ := hxy
  refine ⟨p*a, mul_pos hp ha, ?_⟩
  convert hc hu hz hp.le hq.le hs using 1
  module

private lemma directions_lt (hc : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ∈ openSegment ℝ y z) (hu : Step s x u) (hu' : Step s x (-u))
    (hend : ¬Step s y u) : directions hc hy < directions hc hx := by
  refine lt_of_le_not_ge ?_ (fun h => hend (h (show u ∈ directions hc hx from ⟨hu,hu'⟩)).1)
  intro v hv
  exact ⟨hv.1.transfer hc hz hxy, hv.2.transfer hc hz hxy⟩

private lemma endpoint (hs : IsCompact s) (hv : v ≠ 0) (h : Step s x v) :
    ∃ a : ℝ, 0 < a ∧ x + a • v ∈ s ∧ ¬Step s (x + a • v) v := by
  let L : ℝ →ₗ[ℝ] E := LinearMap.id.smulRight v
  have hi : Function.Injective L := smul_left_injective ℝ hv
  have he : IsClosedEmbedding (fun t : ℝ => x + t • v) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi))
  obtain ⟨t,ht,hmem⟩ := h
  obtain ⟨a,ha,hmax⟩ := (he.isCompact_preimage hs).exists_isGreatest ⟨t,hmem⟩
  refine ⟨a,ht.trans_le (hmax hmem),ha,?_⟩
  rintro ⟨b,hb,hb'⟩
  have hnew : x + (a+b) • v ∈ s := by rwa [add_smul, ← add_assoc]
  exact (lt_add_of_pos_right a hb).not_ge (hmax hnew)

private lemma exists_direction (hx : x ∈ s) (hn : x ∉ extremePoints ℝ s) :
    ∃ v, v ≠ 0 ∧ Step s x v ∧ Step s x (-v) := by
  rw [mem_extremePoints_iff_left, and_iff_right hx] at hn
  push Not at hn
  obtain ⟨y,hy,z,hz,⟨a,b,ha,hb,hs,rfl⟩,hne⟩ := hn
  refine ⟨y-z, sub_ne_zero.mpr ?_, ⟨b,hb,?_⟩, ⟨a,ha,?_⟩⟩
  · rintro rfl
    exact hne (by rw [← add_smul, hs, one_smul])
  · have h : a • y + b • z + b • (y-z) = (a+b) • y := by module
    rwa [h,hs,one_smul]
  · have h : a • y + b • z + a • (-(y-z)) = (a+b) • z := by module
    rwa [h,hs,one_smul]

private lemma exists_endpoints (hs : IsCompact s) (hc : Convex ℝ s)
    (hx : x ∈ s) (hn : x ∉ extremePoints ℝ s) :
    ∃ (y z : E) (hy : y ∈ s) (hz : z ∈ s), x ∈ openSegment ℝ y z ∧
      directions hc hy < directions hc hx ∧ directions hc hz < directions hc hx := by
  obtain ⟨v,hv,hu,hu'⟩ := exists_direction hx hn
  obtain ⟨a,ha,hy,hy'⟩ := endpoint hs hv hu
  obtain ⟨b,hb,hz,hz'⟩ := endpoint hs (neg_ne_zero.mpr hv) hu'
  obtain ⟨p,q,hp,hq,hpq,he⟩ := balance ha hb
  have hxy : x ∈ openSegment ℝ (x + a • v) (x + b • (-v)) := by
    refine ⟨p,q,hp,hq,hpq,?_⟩
    have h : p • (x + a • v) + q • (x + b • (-v)) =
        (p+q) • x + (p*a-q*b) • v := by module
    rw [h,hpq,he,sub_self,zero_smul,one_smul,add_zero]
  exact ⟨_,_,hy,hz,hxy, directions_lt hc hx hy hz hxy hu hu' hy',
    directions_lt hc hx hz hy (by rw [openSegment_symm]; exact hxy)
      hu' (by rwa [neg_neg]) hz'⟩

end Chord
open Chord

/-- Finite-dimensional Minkowski theorem, in the precise form used in
the last paragraph of the proof of Theorem 4.1. -/
theorem convexHull_extremePoints_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s) :
    convexHull ℝ (extremePoints ℝ s) = s := by
  refine Subset.antisymm (convexHull_min extremePoints_subset hc) ?_
  suffices h : ∀ n : ℕ, ∀ (x : E) (hx : x ∈ s), finrank ℝ (directions hc hx) = n →
      x ∈ convexHull ℝ (extremePoints ℝ s) from fun x hx => h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hd
    by_cases he : x ∈ extremePoints ℝ s
    · exact subset_convexHull ℝ _ he
    obtain ⟨y,z,hy,hz,hxy,hy',hz'⟩ := exists_endpoints hs hc hx he
    apply convex_iff_openSegment_subset.mp (convex_convexHull ℝ _)
      (ih _ ((Submodule.finrank_lt_finrank_of_lt hy').trans_eq hd) y hy rfl)
      (ih _ ((Submodule.finrank_lt_finrank_of_lt hz').trans_eq hd) z hz rfl)
    exact hxy

end SynchronousBinary.FourExact
