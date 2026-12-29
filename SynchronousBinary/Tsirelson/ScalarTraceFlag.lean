import SynchronousBinary.Tsirelson.ScalarTraceEnergy
import SynchronousBinary.VonNeumannSupportTrace
import Mathlib.Data.Set.Finite.List

/-! ## Constructing the flag of ranges for Lemma 8.1
Insert the ranges of the word operators in order of increasing cost.
Orthogonalizing even words with equal cost gives a bound on each increment.
Only the residual after the last word is assigned the threshold energy. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I K : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- The projection onto a closed range and the tracial comparison with
the initial projection. -/
def TraceSupports (τ : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ E T : A, IsStarProjection E → T * E = T →
  ∃ R : A, IsStarProjection R ∧ R * T = T ∧ τ R ≤ τ E ∧
    ∀ Z : A, Z * T = 0 → Z * R = 0

open scoped ComplexOrder
open OperatorSupport in
theorem vonNeumann_supports {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) :
    TraceSupports (Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)) := by
  intro E T e h
  let R : M.toStarSubalgebra := ⟨leftSupport (T : H →L[ℂ] H), leftSupport_mem M _ T.property⟩
  refine ⟨R, ?_, Subtype.ext (leftSupport_mul _), support_trace_bound M τ cyc T E R e h rfl, ?_⟩
  · constructor <;> apply Subtype.ext
    · exact (leftSupport_isProjection _).isIdempotentElem.eq
    · exact (leftSupport_isProjection _).isSelfAdjoint.star_eq
  · intro Z hZ
    apply Subtype.ext
    exact mul_support_zero (Z : H →L[ℂ] H) (T : H →L[ℂ] H)
      (congrArg (fun a : M.toStarSubalgebra => (a : H →L[ℂ] H)) hZ)

/-- Finite Gram-Schmidt construction in a tracial ring with supports. -/
theorem orthogonalize (τ : A →ₗ[ℝ] ℝ) (supports : TraceSupports τ)
    (E : A) (e : IsStarProjection E) (T : K → A) (t : ∀ u, T u * E = T u)
    (w : K → ℝ) (s : Finset K) :
    ∃ (P : K → A) (Q : A), IsStarProjection Q ∧ Q + (∑ u ∈ s, P u) = 1 ∧
      (∀ u ∈ s, Q * T u = 0) ∧
      ∀ u ∈ s, IsStarProjection (P u) ∧ τ (P u) ≤ τ E ∧
        (∀ v ∈ s, w v < w u → P u * T v = 0) ∧
        (∀ Z : A, (∀ v ∈ s, w v ≤ w u → Z * T v = 0) → Z * P u = 0) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨fun _ => 0, 1, IsStarProjection.one _, by simp, by simp, by simp⟩
    obtain ⟨k, hk, hm⟩ := Finset.exists_max_image s w h
    obtain ⟨P, Q, hQ, hsum, hkill, good⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
    obtain ⟨R, hR, hRT, bound, ann⟩ := supports E (Q * T k) e (by rw [mul_assoc, t])
    have hQR : Q * R = R := by
      have h := ann (Q - 1) (by rw [sub_mul, ← mul_assoc, hQ.isIdempotentElem.eq, one_mul, sub_self])
      rwa [sub_mul, one_mul, sub_eq_zero] at h
    have hRQ : R * Q = R := by
      simpa only [star_mul, hQ.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq] using
        congrArg star hQR
    have hRT' : R * T k = Q * T k := by rwa [← mul_assoc, hRQ] at hRT
    have hRkill : ∀ u ∈ s.erase k, R * T u = 0 := by
      intro u hu
      rw [← hRQ, mul_assoc, hkill u hu, mul_zero]
    let P' := Function.update P k R
    have old : ∀ u ∈ s.erase k, P' u = P u := fun u hu =>
      Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _
    have new : P' k = R := Function.update_self _ _ _
    refine ⟨P', Q - R, hR.sub_of_mul_eq_left hQ hRQ, ?_, ?_, ?_⟩
    · rw [← Finset.add_sum_erase s P' hk, new, Finset.sum_congr rfl old, ← add_assoc,
        sub_add_cancel, hsum]
    · intro u hu
      rw [sub_mul]
      by_cases he : u = k
      · subst u
        rw [hRT', sub_self]
      have hu' := Finset.mem_erase.mpr ⟨he, hu⟩
      rw [hkill u hu', hRkill u hu', sub_self]
    · intro u hu
      by_cases he : u = k
      · subst u
        rw [new]
        refine ⟨hR, bound, ?_, ?_⟩
        · intro v hv lt
          exact hRkill v (Finset.mem_erase.mpr ⟨fun a => lt.ne (congrArg w a), hv⟩)
        · intro Z hZ
          apply ann
          have hzp : Z * (∑ v ∈ s.erase k, P v) = 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_eq_zero
            intro v hv
            exact (good v hv).2.2.2 Z (fun u hu _ =>
              hZ u (Finset.mem_erase.mp hu).2 (hm u (Finset.mem_erase.mp hu).2))
          have hzq : Z * Q = Z := by
            have h := congrArg (fun a => Z * a) hsum
            simpa only [mul_add, hzp, add_zero, mul_one] using h
          rw [← mul_assoc, hzq, hZ k hk le_rfl]
      have hu' := Finset.mem_erase.mpr ⟨he, hu⟩
      rw [old u hu']
      obtain ⟨p, b, lower, z⟩ := good u hu'
      refine ⟨p, b, ?_, fun Z hZ => z Z (fun v hv => hZ v (Finset.mem_erase.mp hv).2)⟩
      intro v hv lt
      apply lower v _ lt
      apply Finset.mem_erase.mpr
      exact ⟨fun a => by subst v; exact lt.not_ge (hm u hu), hv⟩


/-- Nonzero-cost labels are read from right to left in the product. -/
def word (W : I → A) (E : A) : List I → A
  | [] => E
  | i :: l => star (W i) * word W E l

def cost (c : I → ℝ) (l : List I) : ℝ := (l.map c).sum

lemma cost_cons (c : I → ℝ) (i : I) (l : List I) :
    cost c (i :: l) = c i + cost c l := by simp [cost]

lemma cost_nonneg (c : I → ℝ) (hc : ∀ i, 0 < c i) (l : List I) :
    0 ≤ cost c l := by
  induction l with
  | nil => simp [cost]
  | cons i l ih => rw [cost_cons]; exact add_nonneg (hc i).le ih

variable [Fintype I]

theorem finite_lower_words (c : I → ℝ) (hc : ∀ i, 0 < c i) (H : ℝ) :
    {l : List I | cost c l < H}.Finite := by
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ c i := by
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
      exact ⟨c k, hc k, fun i => hk i (Finset.mem_univ _)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (H / δ)
  apply (List.finite_length_lt I n).subset
  intro l hl
  have h : (l.length : ℝ) * δ ≤ cost c l := by
    clear hl
    induction l with
    | nil => simp [cost]
    | cons i l ih =>
      rw [cost_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add (hmin i) ih
  have ha : (l.length : ℝ) < n := lt_trans ((lt_div_iff₀ hδ).mpr (lt_of_le_of_lt h hl)) hn
  exact_mod_cast ha

abbrev Lower (c : I → ℝ) (H : ℝ) := {l : List I // cost c l < H}

omit [Fintype I] in
/-- Construction of the triangular projection family directly from word
ranges, with no flag assumed. -/
theorem exists_flag (τ : A →ₗ[ℝ] ℝ) (supports : TraceSupports τ)
    (E : A) (e : IsStarProjection E) (W : I → A)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (H : ℝ) (hH : 0 < H)
    [Fintype (Lower c H)] :
    let d := levels (fun u : Lower c H => cost c u.val) H
    ∃ P : Option (Lower c H) → A, (∀ u, IsStarProjection (P u)) ∧ (∑ u, P u) = 1 ∧
      (∀ u, d u = 0 ∨ P u * E = 0) ∧
      (∀ u, τ (P (some u)) ≤ τ E) ∧
      ∀ i u v, c i + d u < d v → P u * W i * P v = 0 := by
  intro d
  let T := fun u : Lower c H => word W E u.val
  let w := fun u : Lower c H => cost c u.val
  have t : ∀ l : List I, word W E l * E = word W E l := by
    intro l
    induction l with
    | nil => exact e.isIdempotentElem.eq
    | cons i l ih => rw [word, mul_assoc, ih]
  obtain ⟨R, Q, q, hs, hQ, g⟩ := orthogonalize τ supports E e T
    (fun u => t _) w Finset.univ
  let P : Option (Lower c H) → A := fun u => u.elim Q R
  have hp : ∀ u, IsStarProjection (P u) := by
    rintro (_|u)
    · exact q
    · exact (g u (Finset.mem_univ u)).1
  have annihilates : ∀ v u, w u < d v → P v * T u = 0 := by
    rintro (_|v) u lt
    · exact hQ _ (Finset.mem_univ _)
    · exact (g v (Finset.mem_univ _)).2.2.1 _ (Finset.mem_univ _) lt
  have le : ∀ v, d v ≤ H := by
    rintro (_|v)
    · exact le_rfl
    · exact v.property.le
  refine ⟨P, hp, by simpa only [Fintype.sum_option, P, Option.elim_none, Option.elim_some] using hs,
    ?_, fun u => (g u (Finset.mem_univ _)).2.1, ?_⟩
  · intro v
    have hn : 0 ≤ d v := by
      cases v with
      | none => exact hH.le
      | some u => exact cost_nonneg c hc u.val
    rcases hn.eq_or_lt with he | lt
    · exact Or.inl he.symm
    · exact Or.inr (annihilates v ⟨[], by simpa [cost] using hH⟩ (by simpa [w, cost] using lt))
  · rintro i (_|u) v lt
    · exact False.elim (lt.not_ge ((le v).trans (le_add_of_nonneg_left (hc i).le)))
    have ha : P v * star (W i) * P (some u) = 0 := by
      apply (g u (Finset.mem_univ _)).2.2.2
      intro z _ hz
      have hu : cost c (i :: z.val) < d v := by
        rw [cost_cons]
        exact lt_of_le_of_lt (add_le_add_right hz (c i)) lt
      rw [mul_assoc]
      exact annihilates v ⟨i :: z.val, lt_of_lt_of_le hu (le v)⟩ hu
    simpa only [star_mul, star_star, star_zero, (hp v).isSelfAdjoint.star_eq,
      (hp (some u)).isSelfAdjoint.star_eq, mul_assoc] using congrArg star ha

end SynchronousBinary.Tsirelson.ScalarTrace
