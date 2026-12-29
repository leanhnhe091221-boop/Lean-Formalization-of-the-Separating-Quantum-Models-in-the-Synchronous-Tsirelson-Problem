import SynchronousBinary.TracialMomentRealization
import SynchronousBinary.FourCStarTrace
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.LinearCombination

/-! Section 3.5. For the sufficiency direction it is possible to bypass the
general extremality criterion for the elliptope. The tracial squared norms
of all linear relations between the symmetries are affine in the moments.
Hence the relations hold in each summand. A single third direction then
determines both the mixed moment and the individual traces. -/
noncomputable section
open scoped ComplexOrder
open SynchronousBinary.TracialWords SynchronousBinary.FourGraded

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace SynchronousBinary.Tsirelson

variable {ι : Type*}

/-- Three pairwise nonparallel planar vectors. -/
def ThreeLines (x y : ι → ℝ) : Prop :=
  ∃ i j k, x i * y j - y i * x j ≠ 0 ∧
    x k * y j - y k * x j ≠ 0 ∧ x i * y k - y i * x k ≠ 0

/-- The Gram matrix of the symmetries, for arbitrary marginals. -/
def symmetryGram (m : Moments ι) : Moments ι :=
  fun i j => 4 * m i j - 2 * m i i - 2 * m j j + 1

namespace Planar

variable {f : List ι → ℂ} (r : FaithfulTracialRealization f)

def moments : Moments ι := fun i j => (r.trace (r.projections i * r.projections j)).re

def S (i : ι) : r.Algebra := r.projections i + r.projections i - 1

abbrev tr : r.Algebra →L[ℝ] ℝ := realTrace r.trace

lemma tr_one : tr r 1 = 1 := by simp [tr, r.normalized]
lemma tr_cyclic (a b : r.Algebra) : tr r (a*b) = tr r (b*a) := by
  simp only [tr, realTrace_apply, r.cyclic a b]

lemma S_star (i : ι) : star (S r i) = S r i := by
  simp [S, (r.isProjection i).isSelfAdjoint.star_eq]

lemma S_square (i : ι) : S r i * S r i = 1 := by
  have h : r.projections i * r.projections i = r.projections i := (r.isProjection i).1
  simp only [S, sub_mul, add_mul, mul_sub, mul_add, h, mul_one, one_mul]
  abel

lemma trace_S (i : ι) : tr r (S r i) = 2 * moments r i i - 1 := by
  have h : r.projections i * r.projections i = r.projections i := (r.isProjection i).1
  simp only [S, map_sub, map_add, tr_one, moments, h]
  change _ = 2 * tr r (r.projections i) - 1
  ring

lemma trace_SS (i j : ι) : tr r (S r i * S r j) = symmetryGram (moments r) i j := by
  have h (k : ι) : r.projections k * r.projections k = r.projections k := (r.isProjection k).1
  simp only [S, sub_mul, add_mul, mul_sub, mul_add, mul_one, one_mul, map_sub, map_add,
    tr_one, symmetryGram, moments, h]
  simp only [tr, realTrace_apply]
  ring

/-- Evaluation of the quadratic form on the relation eₖ - a eᵢ - b eⱼ. -/
def cost (G : Moments ι) (i j k : ι) (a b : ℝ) : ℝ :=
  G k k - a * G i k - b * G j k -
    a * (G k i - a * G i i - b * G j i) -
    b * (G k j - a * G i j - b * G j j)

lemma cost_trace (i j k : ι) (a b : ℝ) :
    cost (symmetryGram (moments r)) i j k a b =
      tr r (star (S r k - a • S r i - b • S r j) *
        (S r k - a • S r i - b • S r j)) := by
  simp only [cost, star_sub, star_smul, star_trivial, S_star, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul, trace_SS]

lemma cost_nonneg (i j k : ι) (a b : ℝ) :
    0 ≤ cost (symmetryGram (moments r)) i j k a b := by
  rw [cost_trace]
  exact (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg _))).1

lemma cost_zero (i j k : ι) (a b : ℝ)
    (h : cost (symmetryGram (moments r)) i j k a b = 0) :
    S r k = a • S r i + b • S r j := by
  rw [cost_trace] at h
  have he := realTrace_faithful r.trace r.faithful _ h
  rw [sub_sub] at he
  exact sub_eq_zero.mp he

lemma decompose_relation {g : List ι → ℂ} (s : FaithfulTracialRealization g)
    {m : Moments ι} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (hm : u • moments r + v • moments s = m)
    {x y : ι → ℝ} (hG : ∀ i j, symmetryGram m i j = x i * x j + y i * y j)
    (i j k : ι) (a b : ℝ)
    (hx : x k = a * x i + b * x j) (hy : y k = a * y i + b * y j) :
    S r k = a • S r i + b • S r j := by
  apply cost_zero
  have hmix (p q : ι) : u * symmetryGram (moments r) p q +
      v * symmetryGram (moments s) p q = symmetryGram m p q := by
    rw [← hm]
    simp only [symmetryGram, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination huv
  have hsum : u * cost (symmetryGram (moments r)) i j k a b +
      v * cost (symmetryGram (moments s)) i j k a b = 0 := by
    calc
      _ = cost (symmetryGram m) i j k a b := by
        simp only [cost, ← hmix]
        ring
      _ = 0 := by
        simp only [cost, hG, hx, hy]
        ring
  have hz : u * cost (symmetryGram (moments r)) i j k a b = 0 := by
    linarith only [hsum, mul_nonneg hu.le (cost_nonneg r i j k a b),
      mul_nonneg hv.le (cost_nonneg s i j k a b)]
  exact (mul_eq_zero.mp hz).resolve_left hu.ne'

lemma trace_mix (i j k : ι) (a b : ℝ)
    (h : S r k = a • S r i + b • S r j) :
    a ^ 2 + b ^ 2 + 2 * a * b * tr r (S r i * S r j) = 1 := by
  have hh := congrArg (tr r) (S_square r k)
  rw [h] at hh
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S_square, map_add,
    map_smul, smul_eq_mul, tr_one, tr_cyclic r (S r j) (S r i)] at hh
  linarith only [hh]

lemma trace_mix_left (i j k : ι) (a b : ℝ)
    (h : S r k = a • S r i + b • S r j) :
    (a ^ 2 + b ^ 2) * tr r (S r i) + 2 * a * b * tr r (S r j) = tr r (S r i) := by
  have hh := congrArg (fun t => tr r (t * S r i)) (S_square r k)
  have he : tr r (S r i * S r j * S r i) = tr r (S r j) := by
    rw [tr_cyclic r _ (S r i), ← mul_assoc, S_square, one_mul]
  rw [h] at hh
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S_square, map_add,
    map_smul, smul_eq_mul, one_mul, he, mul_assoc (S r j) (S r i) (S r i),
    mul_one] at hh
  linarith only [hh]

lemma trace_values (i j k : ι) {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 1 - c ^ 2 ≠ 0)
    (hab : a ^ 2 + b ^ 2 + 2 * a * b * c = 1)
    (h : S r k = a • S r i + b • S r j) :
    tr r (S r i * S r j) = c ∧ tr r (S r i) = 0 ∧ tr r (S r j) = 0 := by
  have hn : 2 * a * b ≠ 0 := by positivity
  have hi : tr r (S r j) = c * tr r (S r i) := by
    apply mul_left_cancel₀ hn
    linear_combination trace_mix_left r i j k a b h - tr r (S r i) * hab
  have hj : tr r (S r i) = c * tr r (S r j) := by
    apply mul_left_cancel₀ hn
    linear_combination trace_mix_left r j i k b a (h.trans (add_comm _ _)) -
      tr r (S r j) * hab
  have hz : tr r (S r i) = 0 := by
    apply mul_left_cancel₀ hc
    linear_combination hj + c * hi
  refine ⟨?_, hz, by rw [hi,hz,mul_zero]⟩
  apply mul_left_cancel₀ hn
  linear_combination trace_mix r i j k a b h - hab

lemma planar_unique {g : List ι → ℂ} (s : FaithfulTracialRealization g)
    {m : Moments ι} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (hm : u • moments r + v • moments s = m)
    {x y : ι → ℝ} (hG : ∀ i j, 4 * m i j - 1 = x i * x j + y i * y j)
    (hb : ∀ i, m i i = 1 / 2) (hl : ThreeLines x y) : moments r = m := by
  obtain ⟨i,j,k,hd,hki,hkj⟩ := hl
  have hsym (p q : ι) : symmetryGram m p q = x p * x q + y p * y q := by
    rw [symmetryGram, hb p, hb q, ← hG p q]
    ring
  have hunit (p : ι) : x p ^ 2 + y p ^ 2 = 1 := by
    nlinarith only [hG p p, hb p]
  let a (p : ι) := (x p * y j - y p * x j) / (x i * y j - y i * x j)
  let b (p : ι) := (x i * y p - y i * x p) / (x i * y j - y i * x j)
  have hx (p : ι) : x p = a p * x i + b p * x j := by
    dsimp [a,b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  have hy (p : ι) : y p = a p * y i + b p * y j := by
    dsimp [a,b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  have rel (p : ι) : S r p = a p • S r i + b p • S r j :=
    decompose_relation r s hu hv huv hm hsym i j p _ _ (hx p) (hy p)
  let c := x i * x j + y i * y j
  have hc : 1 - c ^ 2 ≠ 0 := by
    have he : 1 - c ^ 2 = (x i * y j - y i * x j) ^ 2 := by
      dsimp [c]
      linear_combination -(x j ^ 2 + y j ^ 2) * hunit i - hunit j
    rw [he]
    exact pow_ne_zero _ hd
  have hab : a k ^ 2 + b k ^ 2 + 2 * a k * b k * c = 1 := by
    have h := hunit k
    rw [hx k,hy k] at h
    dsimp [c]
    linear_combination h - a k ^ 2 * hunit i - b k ^ 2 * hunit j
  obtain ⟨hij,hi,hj⟩ := trace_values r i j k (div_ne_zero hki hd)
    (div_ne_zero hkj hd) hc hab (rel k)
  have hdiag (p : ι) : moments r p p = 1 / 2 := by
    have h := trace_S r p
    rw [rel p, map_add, map_smul, map_smul, hi, hj, smul_zero, smul_zero] at h
    linarith only [h]
  have hval (p q : ι) : tr r (S r p * S r q) = x p * x q + y p * y q := by
    rw [rel p, rel q, hx p, hx q, hy p, hy q]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S_square, map_add,
      map_smul, smul_eq_mul, tr_one, tr_cyclic r (S r j) (S r i), hij, c]
    linear_combination -(a p * a q) * hunit i - (b p * b q) * hunit j
  funext p q
  have h := hval p q
  rw [trace_SS, symmetryGram, hdiag p, hdiag q, ← hG p q] at h
  linarith only [h]

end Planar

/-- Theorem 1.3(ii), sufficiency. This holds for any index set, and the
extremality assertion concerns the full moment set including unbalanced tuples. -/
theorem planar_extreme {m : Moments ι} (hm : m ∈ tracialMomentSet ι)
    (hb : ∀ i, m i i = 1 / 2) {x y : ι → ℝ}
    (hG : ∀ i j, 4 * m i j - 1 = x i * x j + y i * y j)
    (hl : ThreeLines x y) : m ∈ (tracialMomentSet ι).extremePoints ℝ := by
  refine ⟨hm, ?_⟩
  rintro m₁ h₁ m₂ h₂ ⟨u,v,hu,hv,huv,he⟩
  obtain ⟨f,r,rfl⟩ := (mem_tracialMomentSet_iff _).mp h₁
  obtain ⟨g,s,rfl⟩ := (mem_tracialMomentSet_iff _).mp h₂
  exact Planar.planar_unique r s hu hv huv he hG hb hl

end SynchronousBinary.Tsirelson
