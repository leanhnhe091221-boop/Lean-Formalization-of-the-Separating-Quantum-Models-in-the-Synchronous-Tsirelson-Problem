import SynchronousBinary.Tsirelson.ScalarTraceBound
import SynchronousBinary.Tsirelson.ScalarTracePure

/-! ## The lower paths of pure powers
The prefix sets in the score formula are computed from the letter costs.
An exponent zero denotes a label not used at the threshold. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace.Pure
open Finset
variable {A I : Type*} [DecidableEq I]

omit [DecidableEq I] in
lemma cost_power (c : I → ℝ) (i : I) (n : ℕ) :
    cost c (List.replicate n i) = n * c i := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [List.replicate_succ, cost_cons, ih, Nat.cast_succ]; ring

variable (c : I → ℝ) (hc : ∀ i, 0 < c i) (H : ℝ) (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)

def prefixWord (i : I) (n : Fin (p i)) : Lower c H :=
  ⟨List.replicate n.val i, by
    rw [cost_power, ← top i (Nat.ne_of_gt (Nat.zero_lt_of_lt n.isLt))]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast n.isLt) (hc i)⟩

def prefixes (i : I) : Finset (Lower c H) :=
  Finset.univ.image (prefixWord c hc H p top i)

lemma prefixes_card (i : I) : (prefixes c hc H p top i).card = p i := by
  have hinj : Function.Injective (prefixWord c hc H p top i) := by
    intro n m he
    apply Fin.ext
    simpa only [prefixWord, List.length_replicate] using
      congrArg (fun w : Lower c H => w.val.length) he
  rw [prefixes, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma prefixes_inter (i j : I) (hne : i ≠ j) (hi : p i ≠ 0) (hj : p j ≠ 0) :
    (prefixes c hc H p top i ∩ prefixes c hc H p top j).card = 1 := by
  let zi : Fin (p i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  let zj : Fin (p j) := ⟨0, Nat.pos_of_ne_zero hj⟩
  let root := prefixWord c hc H p top i zi
  have root_i : root ∈ prefixes c hc H p top i := mem_image.mpr ⟨zi, mem_univ _, rfl⟩
  have root_j : root ∈ prefixes c hc H p top j :=
    mem_image.mpr ⟨zj, mem_univ _, Subtype.ext rfl⟩
  have eq : prefixes c hc H p top i ∩ prefixes c hc H p top j = {root} := by
    ext u
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hu, hv⟩
      obtain ⟨n, _, rfl⟩ := mem_image.mp hu
      obtain ⟨m, _, h⟩ := mem_image.mp hv
      have hnm : List.replicate m.val j = List.replicate n.val i := congrArg Subtype.val h
      by_cases hn : n.val = 0
      · exact congrArg (prefixWord c hc H p top i) (Fin.ext hn)
      have hi' : i ∈ List.replicate m.val j := hnm.symm ▸
        (List.mem_replicate.mpr ⟨hn, rfl⟩ : i ∈ List.replicate n.val i)
      exact (hne (List.eq_of_mem_replicate hi')).elim
    · rintro rfl
      exact ⟨root_i, root_j⟩
  rw [eq, card_singleton]

variable [Ring A] [StarRing A] [Algebra ℝ A] [Fintype I] [Fintype (Lower c H)]

/-- Lemma 8.2 in the pure-power word coordinates, with the exponents and
all off-diagonal terms evaluated. -/
theorem pure_powers (σ : A →ₗ[ℝ] ℝ) (hσ : σ 1 = 1)
    (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (r : ℝ) (hr : r ≠ 0) (a : I → Lower c H → ℝ)
    (V : I → Lower c H → A) (U : I → A)
    (hV : ∀ i j, i ≠ j → ∀ u, V i u * V j u = 0)
    (unused : ∀ i, p i = 0 → U i = 0)
    (M R : I → I → ℝ) (f : I → ℝ) :
    let P := prefixes c hc H p top
    score σ r a P V U M R f = constantTerm r a M f + r^3 *
      ∑ i, (ell r a P M f i * σ (X U i) +
        ∑ j, if i = j then p i * M i i * σ (X U i ^ 2)
              else M i j * σ (X U i * X U j) + R i j * σ (Y U i * Y U j)) := by
  intro P
  have common : ∀ i j, i ≠ j → (P i ∩ P j).card = 1 ∨ U i = 0 ∨ U j = 0 := by
    intro i j ne
    by_cases hi : p i = 0
    · exact Or.inr (Or.inl (unused i hi))
    by_cases hj : p j = 0
    · exact Or.inr (Or.inr (unused j hj))
    exact Or.inl (prefixes_inter c hc H p top i j ne hi hj)
  simpa only [P, prefixes_card] using score_transfer σ hσ cyc r hr a P V U hV common M R f

end SynchronousBinary.Tsirelson.ScalarTrace.Pure
