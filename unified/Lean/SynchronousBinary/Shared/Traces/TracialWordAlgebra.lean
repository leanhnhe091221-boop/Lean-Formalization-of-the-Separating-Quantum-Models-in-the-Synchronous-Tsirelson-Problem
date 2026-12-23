import SynchronousBinary.Shared.Traces.TracialWordVacuum
import Mathlib.Topology.Algebra.StarSubalgebra

/-! The word span and its norm closure, with the tracial vacuum functional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialWords
open FourWordSpan
variable {ι A : Type*} [Ring A] [Algebra ℂ A]

def allWordSpan (P : ι → A) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (wordValue P))

theorem word_mem_allWordSpan (P : ι → A) (w : List ι) :
    wordValue P w ∈ allWordSpan P := Submodule.subset_span ⟨w, rfl⟩

theorem allWordSpan_one (P : ι → A) : (1 : A) ∈ allWordSpan P :=
  word_mem_allWordSpan P []

theorem allWordSpan_mul (P : ι → A) {x y : A}
    (hx : x ∈ allWordSpan P) (hy : y ∈ allWordSpan P) : x*y ∈ allWordSpan P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [← wordValue_append]
      exact word_mem_allWordSpan P _
    | zero => simpa using (allWordSpan P).zero_mem
    | add y z _ _ hy hz => simpa only [mul_add] using (allWordSpan P).add_mem hy hz
    | smul c y _ hy => simpa only [mul_smul_comm] using (allWordSpan P).smul_mem c hy
  | zero => simpa using (allWordSpan P).zero_mem
  | add x z _ _ hx hz => simpa only [add_mul] using (allWordSpan P).add_mem hx hz
  | smul c x _ hx => simpa only [smul_mul_assoc] using (allWordSpan P).smul_mem c hx

variable [StarRing A] [StarModule ℂ A]

theorem allWordSpan_star (P : ι → A) (hP : ∀ i, IsSelfAdjoint (P i))
    {x : A} (hx : x ∈ allWordSpan P) : star x ∈ allWordSpan P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [← wordValue_reverse P hP]
    exact word_mem_allWordSpan P _
  | zero => simpa using (allWordSpan P).zero_mem
  | add x y _ _ hx hy => simpa only [star_add] using (allWordSpan P).add_mem hx hy
  | smul c x _ hx => simpa only [star_smul] using (allWordSpan P).smul_mem (star c) hx

def wordAlgebra (P : ι → A) (hP : ∀ i, IsSelfAdjoint (P i)) : StarSubalgebra ℂ A where
  carrier := allWordSpan P
  zero_mem' := (allWordSpan P).zero_mem
  add_mem' := (allWordSpan P).add_mem
  one_mem' := allWordSpan_one P
  mul_mem' := allWordSpan_mul P
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (allWordSpan P).smul_mem c (allWordSpan_one P)
  star_mem' := allWordSpan_star P hP

variable (f : List ι → ℂ) (hf : IsTracialWordState f)

def generatedAlgebra : StarSubalgebra ℂ (Hilbert f hf →L[ℂ] Hilbert f hf) :=
  (wordAlgebra (projectionOperator f hf) (projectionOperator_selfAdjoint f hf)).topologicalClosure

theorem vacuumFunctional_span_cyclic {x y : Hilbert f hf →L[ℂ] Hilbert f hf}
    (hx : x ∈ allWordSpan (projectionOperator f hf))
    (hy : y ∈ allWordSpan (projectionOperator f hf)) :
    vacuumFunctional f hf (x*y) = vacuumFunctional f hf (y*x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact vacuumFunctional_words_cyclic f hf u v
    | zero => simp
    | add y z _ _ hy hz => simp only [mul_add, add_mul, map_add, hy, hz]
    | smul c y _ hy => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy]
  | zero => simp
  | add x z _ _ hx hz => simp only [add_mul, mul_add, map_add, hx, hz]
  | smul c x _ hx => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]

theorem vacuumFunctional_generated_cyclic {x y : Hilbert f hf →L[ℂ] Hilbert f hf}
    (hx : x ∈ generatedAlgebra f hf) (hy : y ∈ generatedAlgebra f hf) :
    vacuumFunctional f hf (x*y) = vacuumFunctional f hf (y*x) := by
  change x ∈ closure (allWordSpan (projectionOperator f hf) : Set _) at hx
  change y ∈ closure (allWordSpan (projectionOperator f hf) : Set _) at hy
  refine closure_minimal (t := {a | vacuumFunctional f hf (a*y) = vacuumFunctional f hf (y*a)})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hx
  intro a ha
  refine closure_minimal (t := {b | vacuumFunctional f hf (a*b) = vacuumFunctional f hf (b*a)})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hy
  intro b hb
  exact vacuumFunctional_span_cyclic f hf ha hb

end SynchronousBinary.TracialWords
