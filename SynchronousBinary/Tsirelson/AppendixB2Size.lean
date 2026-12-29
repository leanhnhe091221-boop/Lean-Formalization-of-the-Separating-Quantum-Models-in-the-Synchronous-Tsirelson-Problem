import SynchronousBinary.Tsirelson.AppendixB2Form
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Square-sum estimates used to transfer the exact finite coefficients to the
central eigenvectors. Bounds are stated over all finite subsets, so they apply
equally to a single band and to a Hilbert–Schmidt array. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB

structure Size {ι : Type} (x : ι → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : ∀ s : Finset ι, (∑ i ∈ s, x i ^ 2) ≤ a ^ 2

structure Near {ι : Type} (x y : ι → ℝ) (a e : ℝ) : Prop where
  left : Size x a
  right : Size y a
  diff : Size (fun i => x i - y i) e

variable {ι κ : Type} {x y z w : ι → ℝ} {a b d e : ℝ}

theorem Size.sum_abs_mul (hx : Size x a) (hy : Size y b) (s : Finset ι) :
    ∑ i ∈ s, |x i * y i| ≤ a * b := by
  simp only [abs_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |x i|) (fun i => |y i|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hx.nonneg, hx.bound s⟩)
    (Real.sqrt_le_iff.mpr ⟨hy.nonneg, hy.bound s⟩) (Real.sqrt_nonneg _) hx.nonneg)

theorem Size.summable_mul (hx : Size x a) (hy : Size y b) :
    Summable (fun i => x i * y i) :=
  summable_abs_iff.mp (summable_of_sum_le (fun _ => abs_nonneg _) (hx.sum_abs_mul hy))

theorem Size.add (hx : Size x a) (hy : Size y b) :
    Size (fun i => x i + y i) (a+b) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg, fun s => ?_⟩
  calc
    _ ≤ ∑ i ∈ s, (x i ^ 2 + y i ^ 2 + 2 * |x i * y i|) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [le_abs_self (x i * y i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hx.bound s, hy.bound s, hx.sum_abs_mul hy s]

theorem Size.sub (hx : Size x a) (hy : Size y b) :
    Size (fun i => x i - y i) (a+b) := by
  have hn : Size (fun i => -y i) b := ⟨hy.nonneg, fun s => by simpa using hy.bound s⟩
  simpa only [sub_eq_add_neg] using hx.add hn

theorem Size.comp (hx : Size x a) (σ : κ → ι) (hinj : Function.Injective σ) :
    Size (fun i => x (σ i)) a := by
  classical
  refine ⟨hx.nonneg, fun s => ?_⟩
  simpa only [Finset.sum_image hinj.injOn] using hx.bound (s.image σ)

theorem Size.weight (hx : Size x a) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    Size (fun i => x i * c i) a := by
  refine ⟨hx.nonneg, fun s => le_trans ?_ (hx.bound s)⟩
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)

theorem Size.tensor {v : κ → ℝ} (hx : Size x a) (hv : Size v b) :
    Size (fun ij : ι × κ => x ij.1 * v ij.2) (a*b) := by
  classical
  refine ⟨mul_nonneg hx.nonneg hv.nonneg, fun s => ?_⟩
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := by
    intro ij hij
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hij, Finset.mem_image_of_mem _ hij⟩
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_product]
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (hx.bound _) (hv.bound _) (by positivity) (sq_nonneg _)

theorem Near.add (h : Near x y a d) (k : Near z w b e) :
    Near (fun i => x i + z i) (fun i => y i + w i) (a+b) (d+e) :=
  ⟨h.left.add k.left, h.right.add k.right, by
    simpa only [add_sub_add_comm] using h.diff.add k.diff⟩

theorem Near.sub (h : Near x y a d) (k : Near z w b e) :
    Near (fun i => x i - z i) (fun i => y i - w i) (a+b) (d+e) :=
  ⟨h.left.sub k.left, h.right.sub k.right, by
    simpa only [sub_sub_sub_comm] using h.diff.sub k.diff⟩

theorem Near.comp (h : Near x y a d) (σ : κ → ι) (hinj : Function.Injective σ) :
    Near (fun i => x (σ i)) (fun i => y (σ i)) a d :=
  ⟨h.left.comp σ hinj, h.right.comp σ hinj, h.diff.comp σ hinj⟩

theorem Near.weight (h : Near x y a d) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    Near (fun i => x i * c i) (fun i => y i * c i) a d :=
  ⟨h.left.weight c hc, h.right.weight c hc, by simpa only [sub_mul] using h.diff.weight c hc⟩

theorem Near.tensor {v t : κ → ℝ} (h : Near x y a d) (k : Near v t b e) :
    Near (fun ij : ι × κ => x ij.1 * v ij.2) (fun ij : ι × κ => y ij.1 * t ij.2)
      (a*b) (d*b + a*e) := by
  refine ⟨h.left.tensor k.left, h.right.tensor k.right, ?_⟩
  convert (h.diff.tensor k.left).add (h.right.tensor k.diff) using 1
  ext ij
  ring

theorem Near.dot (h : Near x y a d) (k : Near z w b e) :
    |(∑' i, x i * z i) - ∑' i, y i * w i| ≤ d*b + a*e := by
  have hu := h.left.summable_mul k.left
  have hv := h.right.summable_mul k.right
  have ht : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, (x i * z i - y i * w i))
      Filter.atTop (nhds ((∑' i, x i * z i) - ∑' i, y i * w i)) := hu.hasSum.sub hv.hasSum
  apply le_of_tendsto ht.abs
  apply Filter.Eventually.of_forall
  intro s
  rw [Finset.sum_sub_distrib]
  have heq : (∑ i ∈ s, x i * z i) - (∑ i ∈ s, y i * w i) =
      (∑ i ∈ s, (x i - y i) * z i) + ∑ i ∈ s, y i * (z i - w i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  exact (abs_add_le _ _).trans
    (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (h.diff.sum_abs_mul k.left _))
      ((Finset.abs_sum_le_sum_abs _ _).trans (h.right.sum_abs_mul k.diff _)))

end SynchronousBinary.Tsirelson.AppendixB
