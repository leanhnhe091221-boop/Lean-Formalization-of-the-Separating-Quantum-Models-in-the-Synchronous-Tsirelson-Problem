import SynchronousBinary.Tsirelson.Permute
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp

/-! Appendix A.2. The action on the unused labels fixes the entire gap
field. Subtracting a transposed linear relation gives equal coefficients. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι κ J : Type*}

def selectedField (e : ι → L) (o : ι) (s : J → ι) : Subfield L :=
  Subfield.closure (Set.range (fun i => e (s i) - e o))

theorem selectedField.fixed {e : ι → L} {o : ι} {s : J → ι}
    {σ : L ≃ₐ[K] L} (ho : σ (e o) = e o) (hs : ∀ i, σ (e (s i)) = e (s i))
    {x : L} (hx : x ∈ selectedField e o s) : σ x = x := by
  refine Subfield.closure_induction (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    rw [map_sub,hs,ho]
  · exact map_one _
  · intro x y _ _ h h'
    rw [map_add,h,h']
  · intro x _ h
    rw [map_neg,h]
  · intro x _ h
    rw [map_inv₀,h]
  · intro x y _ _ h h'
    rw [map_mul,h,h']

variable [Fintype κ]

theorem unused_coefficients {e : ι → L} (h : Permute.Full K e) (he : Function.Injective e)
    (o : ι) (s : J → ι) (u : κ → ι) (hu : Function.Injective u)
    (ho : ∀ i, o ≠ u i) (hs : ∀ j i, s j ≠ u i) (c : κ → L)
    (hc : ∀ i, c i ∈ selectedField e o s)
    (hl : (∑ i, c i * (e (u i) - e o)) ∈ selectedField e o s) :
    ∀ i j, c i = c j := by
  classical
  intro i j
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨σ,hσ⟩ := h (Equiv.swap (u i) (u j))
  have ho' : σ (e o) = e o := by rw [hσ,Equiv.swap_apply_of_ne_of_ne (ho i) (ho j)]
  have hs' (l : J) : σ (e (s l)) = e (s l) := by
    rw [hσ,Equiv.swap_apply_of_ne_of_ne (hs l i) (hs l j)]
  have hc' (l : κ) := selectedField.fixed ho' hs' (hc l)
  have hsum := selectedField.fixed ho' hs' hl
  simp only [map_sum,map_mul,map_sub,hc',ho',hσ] at hsum
  have hj : j ∈ (univ : Finset κ).erase i := mem_erase.mpr ⟨(Ne.symm hij),mem_univ _⟩
  let t := ((univ : Finset κ).erase i).erase j
  have ht :
      (∑ l ∈ t, c l * (e (Equiv.swap (u i) (u j) (u l)) - e o)) =
      ∑ l ∈ t, c l * (e (u l) - e o) := by
    apply sum_congr rfl
    intro l hl
    obtain ⟨hlj,hl'⟩ := mem_erase.mp hl
    have hli := (mem_erase.mp hl').1
    rw [Equiv.swap_apply_of_ne_of_ne (hu.ne hli) (hu.ne hlj)]
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ hj,← add_sum_erase _ _ hj, Equiv.swap_apply_left,
    Equiv.swap_apply_right, ht] at hsum
  have hmul : (c i - c j) * (e (u j) - e (u i)) = 0 := by linear_combination hsum
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
    (sub_ne_zero.mpr (he.ne (hu.ne (Ne.symm hij)))))

/-- If the sum of the unused gaps is outside the gap field the constant
and all unused gaps are linearly independent over that field. -/
theorem unused_linear_obstruction {e : ι → L} (h : Permute.Full K e) (he : Function.Injective e)
    (o : ι) (s : J → ι) (u : κ → ι) (hu : Function.Injective u)
    (ho : ∀ i, o ≠ u i) (hs : ∀ j i, s j ≠ u i) (c : κ → L)
    (hc : ∀ i, c i ∈ selectedField e o s)
    (hl : (∑ i, c i * (e (u i) - e o)) ∈ selectedField e o s)
    (hF : (∑ i, (e (u i) - e o)) ∉ selectedField e o s) :
    ∀ i, c i = 0 := by
  have heq := unused_coefficients h he o s u hu ho hs c hc hl
  intro i
  by_contra hi
  apply hF
  have hmul : (∑ j, c j * (e (u j) - e o)) = c i * ∑ j, (e (u j) - e o) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [heq j i]
  rw [hmul] at hl
  simpa only [inv_mul_cancel_left₀ hi] using
    (selectedField e o s).mul_mem ((selectedField e o s).inv_mem (hc i)) hl

end SynchronousBinary.Tsirelson.Word
