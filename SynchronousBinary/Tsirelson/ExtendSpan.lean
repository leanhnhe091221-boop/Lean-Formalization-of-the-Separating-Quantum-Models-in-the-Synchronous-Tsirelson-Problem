import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.StarAlgHom

/-! Section 17.1. A trace-compatible map on all unitaries extends to the
algebraic span. The submodule of pairs keeps track of its graph so that
independence of every linear presentation follows from faithfulness. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Extend

variable {A B : Type*} [CStarAlgebra A] [Ring B] [Algebra ℂ B]
    (f : unitary A → B)

def graph : Submodule ℂ (A × B) :=
  Submodule.span ℂ (Set.range fun u : unitary A => (u.val, f u))

theorem graph_unitary (u : unitary A) : (u.val, f u) ∈ graph f :=
  Submodule.subset_span ⟨u, rfl⟩

theorem graph_full (a : A) : ∃ b : B, (a, b) ∈ graph f := by
  obtain ⟨u, c, rfl, _⟩ := CStarAlgebra.exists_sum_four_unitary a
  refine ⟨∑ i, c i • f (u i), ?_⟩
  have h : (∑ i, c i • ((u i).val, f (u i))) ∈ graph f :=
    (graph f).sum_mem fun i _ => (graph f).smul_mem _ (graph_unitary f _)
  simp only [Fin.sum_univ_four] at h ⊢
  exact h

theorem graph_mul (hm : ∀ u v, f (u*v) = f u * f v)
    {p q : A × B} (hp : p ∈ graph f) (hq : q ∈ graph f) : p * q ∈ graph f := by
  unfold graph at hp hq
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x * y ∈ graph f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    change ((u*v).val, f u * f v) ∈ graph f
    rw [← hm]
    exact graph_unitary _ _
  · intro y _; rw [zero_mul]; exact (graph f).zero_mem
  · intro x _; rw [mul_zero]; exact (graph f).zero_mem
  · intro x y z _ _ _ h k; rw [add_mul]; exact (graph f).add_mem h k
  · intro x y z _ _ _ h k; rw [mul_add]; exact (graph f).add_mem h k
  · intro c x y _ _ h; rw [smul_mul_assoc]; exact (graph f).smul_mem _ h
  · intro c x y _ _ h; rw [mul_smul_comm]; exact (graph f).smul_mem _ h

theorem graph_star [StarRing B] [StarModule ℂ B] (hs : ∀ u, f (star u) = star (f u))
    {p : A × B} (hp : p ∈ graph f) : star p ∈ graph f := by
  unfold graph at hp
  refine Submodule.span_induction (p := fun x _ => star x ∈ graph f) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, rfl⟩
    change ((star u).val, star (f u)) ∈ graph f
    rw [← hs]
    exact graph_unitary _ _
  · rw [star_zero]; exact (graph f).zero_mem
  · intro x y _ _ h k; rw [star_add]; exact (graph f).add_mem h k
  · intro c x _ h; rw [star_smul]; exact (graph f).smul_mem _ h

variable (τ : A →ₗ[ℂ] ℂ) (θ : B →ₗ[ℂ] ℂ)

theorem graph_trace (ht : ∀ u : unitary A, θ (f u) = τ u.val)
    {p : A × B} (hp : p ∈ graph f) : θ p.2 = τ p.1 := by
  unfold graph at hp
  refine Submodule.span_induction (p := fun x _ => θ x.2 = τ x.1) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, rfl⟩; exact ht u
  · simp
  · intro x y _ _ h k; simp [h,k]
  · intro c x _ h; simp [h]

variable [StarRing B] [StarModule ℂ B]

/-- Faithfulness removes the ambiguity in the value of a linear combination.
The resulting unital star homomorphism agrees with the prescribed values. -/
theorem extend_span (h1 : f 1 = 1) (hm : ∀ u v, f (u*v) = f u * f v)
    (hs : ∀ u, f (star u) = star (f u)) (ht : ∀ u : unitary A, θ (f u) = τ u.val)
    (hτ : ∀ a, τ (star a * a) = 0 → a = 0)
    (hθ : ∀ b, θ (star b * b) = 0 → b = 0) :
    ∃ F : A →⋆ₐ[ℂ] B, Function.Injective F ∧ (∀ a, θ (F a) = τ a) ∧
      ∀ u : unitary A, F u.val = f u := by
  choose F hF using graph_full f
  have unique (a : A) (b : B) (hb : (a, b) ∈ graph f) : F a = b := by
    have he := (graph f).sub_mem (hF a) hb
    have ht' := graph_trace f τ θ ht (graph_mul f hm (graph_star f hs he) he)
    change θ (star (F a - b) * (F a - b)) = τ (star (a - a) * (a - a)) at ht'
    rw [sub_self, mul_zero, map_zero] at ht'
    exact sub_eq_zero.mp (hθ _ ht')
  have hF1 : F 1 = 1 := by rw [← h1]; exact unique _ _ (graph_unitary f 1)
  let G : A →⋆ₐ[ℂ] B :=
    { toFun := F
      map_zero' := unique _ _ (graph f).zero_mem
      map_one' := hF1
      map_add' := fun x y => unique _ _ ((graph f).add_mem (hF x) (hF y))
      map_mul' := fun x y => unique _ _ (graph_mul f hm (hF x) (hF y))
      map_star' := fun x => unique _ _ (graph_star f hs (hF x))
      commutes' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hF1]
        exact unique _ _ ((graph f).smul_mem z (hF 1)) }
  have he (a : A) : θ (G a) = τ a := graph_trace f τ θ ht (hF a)
  refine ⟨G, ?_, he, fun u => unique _ _ (graph_unitary f u)⟩
  apply (injective_iff_map_eq_zero G).mpr
  intro a ha
  apply hτ
  rw [← he, map_mul, ha, mul_zero, map_zero]

end SynchronousBinary.Tsirelson.Extend
