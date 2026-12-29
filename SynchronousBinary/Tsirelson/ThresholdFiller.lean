import SynchronousBinary.MatrixSpectralCut
import Mathlib.Tactic

/-! §11.1. Exact diagonal filler in a two-fold amplification. We use a
permutation of bounded partial sums and two differently paired copies to
avoid a parity restriction on the original dimension. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem next_bounded (h : ι → ℝ) {R : ℝ} (hb : ∀ i, |h i| ≤ R)
    {s : Finset ι} (hs : s.Nonempty) {x : ℝ} (hx : |x| ≤ R)
    (hz : x + ∑ i ∈ s, h i = 0) : ∃ i ∈ s, |x + h i| ≤ R := by
  rcases le_total 0 x with hx'|hx'
  · have hi : ∃ i ∈ s, h i ≤ 0 := by
      by_contra! hn
      linarith [Finset.sum_pos hn hs]
    obtain ⟨i, hi, he⟩ := hi
    refine ⟨i, hi, abs_le.mpr ?_⟩
    constructor <;> linarith [abs_le.mp (hb i), abs_le.mp hx]
  · have hi : ∃ i ∈ s, 0 ≤ h i := by
      by_contra! hn
      linarith [Finset.sum_neg hn hs]
    obtain ⟨i, hi, he⟩ := hi
    refine ⟨i, hi, abs_le.mpr ?_⟩
    constructor <;> linarith [abs_le.mp (hb i), abs_le.mp hx]

private theorem bounded_path (h : ι → ℝ) {R : ℝ} (hb : ∀ i, |h i| ≤ R)
    (b : ι) (s : Finset ι) (hbs : b ∉ s) (x : ℝ) (hx : |x| ≤ R)
    (hz : x + ∑ i ∈ s, h i = 0) :
    ∃ (t : ι → ℝ) (σ : Equiv.Perm ι), (∀ i, |t i| ≤ R) ∧ t b = 0 ∧ t (σ b) = x ∧
      (∀ i ∈ s, t (σ i) = t i + h i) ∧ (∀ i, i ≠ b → i ∉ s → σ i = i) := by
  induction s using Finset.eraseInduction generalizing x with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      simp only [Finset.sum_empty, add_zero] at hz
      refine ⟨fun _ => 0, Equiv.refl ι, fun _ => ?_, rfl, hz.symm, by simp, by simp⟩
      simpa [hz] using hx
    · obtain ⟨i, hi, he⟩ := next_bounded h hb hs hx hz
      have ib : i ≠ b := by rintro rfl; contradiction
      have hz' : x + h i + ∑ j ∈ s.erase i, h j = 0 := by
        rw [add_assoc, Finset.add_sum_erase _ _ hi, hz]
      obtain ⟨t, σ, hbound, ht, hσ, hstep, hout⟩ := ih i hi
        (fun hm => hbs (Finset.mem_of_mem_erase hm)) (x + h i) he hz'
      have hiσ : σ i = i := hout i ib (Finset.notMem_erase _ _)
      have hne (j : ι) (hj : j ≠ i) : σ j ≠ i := fun e => hj (σ.injective (e.trans hiσ.symm))
      refine ⟨Function.update t i x, (Equiv.swap b i).trans σ, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · simpa [hj] using hx
        · simpa [hj] using hbound j
      · simpa [Ne.symm ib] using ht
      · simp [hiσ]
      · intro j hj
        by_cases ji : j = i
        · subst j
          simpa [hne b (Ne.symm ib)] using hσ
        · have jb : j ≠ b := by rintro rfl; contradiction
          simpa [Equiv.swap_apply_of_ne_of_ne jb ji, ji, hne j ji] using
            hstep j (Finset.mem_erase.mpr ⟨ji, hj⟩)
      · intro j jb hj
        have ji : j ≠ i := by rintro rfl; contradiction
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne jb ji]
        exact hout j jb (fun hm => hj (Finset.mem_of_mem_erase hm))

variable [Fintype ι]

/-- A traceless bounded tuple is the difference between a permutation of one
bounded tuple and that tuple. -/
theorem bounded_permutation [Nonempty ι] (h : ι → ℝ) {R : ℝ} (hb : ∀ i, |h i| ≤ R)
    (hz : ∑ i, h i = 0) :
    ∃ (t : ι → ℝ) (σ : Equiv.Perm ι), (∀ i, |t i| ≤ R) ∧ (∀ i, t (σ i) - t i = h i) := by
  obtain ⟨b⟩ := ‹Nonempty ι›
  obtain ⟨t, σ, hbound, ht, hσ, hstep, _⟩ := bounded_path h hb b (Finset.univ.erase b)
    (Finset.notMem_erase _ _) (h b) (hb b) (by rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), hz])
  refine ⟨t, σ, hbound, ?_⟩
  intro i
  by_cases hi : i = b
  · subst i; rw [ht, hσ, sub_zero]
  · rw [hstep i (by simp [hi]), add_sub_cancel_left]


/-- The 2-by-2 projections from Lemma 11.1 in parallel. The two choices
s = ±1 have opposite off-diagonal entries. -/
def edge (x : ι → ℝ) (s : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let a := fun i => (1 + (x i : ℂ)) / 2
  let b := fun i => (s : ℂ) * (Real.sqrt (1 - x i ^ 2) : ℂ) / 2
  let d := fun i => (1 - (x i : ℂ)) / 2
  fromBlocks (diagonal a) (diagonal b) (diagonal b) (diagonal d)

theorem edge_projection (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (s : ℝ) (hs : s^2 = 1) :
    IsStarProjection (edge x s) := by
  have hroot (i : ι) : ((s : ℂ) * (Real.sqrt (1 - x i ^ 2) : ℂ))^2 = 1 - (x i : ℂ)^2 := by
    have hi : 0 ≤ 1 - x i ^ 2 := by nlinarith [sq_abs (x i), hx i, abs_nonneg (x i)]
    rw [mul_pow, ← Complex.ofReal_pow, hs, Complex.ofReal_one, one_mul,
      ← Complex.ofReal_pow, Real.sq_sqrt hi, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
  rw [isStarProjection_iff']
  constructor
  · simp only [edge, fromBlocks_multiply, diagonal_mul_diagonal, diagonal_add]
    congr 2 <;> funext i
    · linear_combination (1/4 : ℂ) * hroot i
    · ring
    · ring
    · linear_combination (1/4 : ℂ) * hroot i
  · simp [edge, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, diagonal_conjTranspose]

theorem edge_trace (x : ι → ℝ) (s : ℝ) : (edge x s).trace = (Fintype.card ι : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, edge, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, diagonal_apply_eq, ← Finset.sum_add_distrib]
  convert (show (∑ _ : ι, (1 : ℂ)) = (Fintype.card ι : ℂ) by simp) using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def paired (x : ι → ℝ) (e : Equiv.Perm (ι ⊕ ι)) (s : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := (edge x s).submatrix e e

theorem paired_projection (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (e : Equiv.Perm (ι ⊕ ι)) (s : ℝ) (hs : s^2 = 1) :
    IsStarProjection (paired x e s) := by
  have hp := edge_projection x hx s hs
  rw [isStarProjection_iff'] at hp ⊢
  unfold paired
  constructor
  · rw [submatrix_mul_equiv, hp.1]
  · rw [Matrix.star_eq_conjTranspose, conjTranspose_submatrix,
      ← Matrix.star_eq_conjTranspose, hp.2]

theorem paired_trace (x : ι → ℝ) (e : Equiv.Perm (ι ⊕ ι)) (s : ℝ) :
    (paired x e s).trace = (Fintype.card ι : ℂ) := by
  rw [← edge_trace x s]
  exact Equiv.sum_comp e (fun i => edge x s i i)

omit [Fintype ι] in
theorem edge_pair (x : ι → ℝ) :
    edge x 1 + edge x (-1) - 1 =
      diagonal (Sum.elim (fun i => (x i : ℂ)) (fun i => -(x i : ℂ))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases he : i = j <;> simp [edge, one_apply, he]
    | inr j =>
      by_cases he : i = j <;> simp [edge, one_apply, he]
      ring
  | inr i =>
    cases j with
    | inl j =>
      by_cases he : i = j <;> simp [edge, one_apply, he]
      ring
    | inr j =>
      by_cases he : i = j <;> simp [edge, one_apply, he]

omit [Fintype ι] in
theorem paired_pair (x : ι → ℝ) (e : Equiv.Perm (ι ⊕ ι)) :
    paired x e 1 + paired x e (-1) - 1 =
      diagonal ((Sum.elim (fun i => (x i : ℂ)) (fun i => -(x i : ℂ))) ∘ e) := by
  rw [← submatrix_diagonal_equiv, ← edge_pair, submatrix_sub, submatrix_add]
  simp only [Pi.sub_apply, Pi.add_apply, submatrix_one_equiv, paired]


set_option maxHeartbeats 800000 in
/-- Exact filler for a bounded traceless diagonal in a twofold amplification.
There are 4L projections, each of half the total rank, independently of the
number of entries. -/
theorem diagonal_filler [Nonempty ι] (L : ℕ) (hL : 0 < L)
    (h : ι → ℝ) (hb : ∀ i, |h i| ≤ L) (hz : ∑ i, h i = 0) :
    ∃ Q : (Fin L × Fin 4) → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, (∀ j, IsStarProjection (Q j)) ∧
      (∀ j, (Q j).trace = (Fintype.card ι : ℂ)) ∧
      (∑ j, (Q j - (1/2:ℂ) • 1)) =
        Matrix.fromBlocks (Matrix.diagonal (fun i => (h i:ℂ))) 0 0
          (Matrix.diagonal (fun i => (h i:ℂ))) := by
  obtain ⟨t, σ, ht, hs⟩ := bounded_permutation h hb hz
  let x := fun i => t i / L
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    rw [show x i = t i / L from rfl, abs_div, abs_of_pos hL', div_le_iff₀ hL', one_mul]
    exact ht i
  let e : Equiv.Perm (ι ⊕ ι) := Equiv.sumCongr σ (Equiv.refl ι)
  let f : Equiv.Perm (ι ⊕ ι) := (Equiv.sumComm ι ι).trans e
  let P : Fin 4 → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    ![paired x e 1, paired x e (-1), paired x f 1, paired x f (-1)]
  refine ⟨fun j => P j.2, ?_, ?_, ?_⟩
  · rintro ⟨_, k⟩
    fin_cases k <;> apply paired_projection _ hx <;> norm_num
  · rintro ⟨_, k⟩
    fin_cases k <;> apply paired_trace
  · have he : (∑ k, (P k - (1/2:ℂ) • 1)) =
        (paired x e 1 + paired x e (-1) - 1) + (paired x f 1 + paired x f (-1) - 1) := by
      rw [Fin.sum_univ_four]
      rw [show P 0 = paired x e 1 from rfl, show P 1 = paired x e (-1) from rfl,
        show P 2 = paired x f 1 from rfl, show P 3 = paired x f (-1) from rfl]
      module
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      he, paired_pair, paired_pair, diagonal_add, fromBlocks_diagonal,
      ← Nat.cast_smul_eq_nsmul ℂ, ← diagonal_smul]
    congr 1
    have heq (i : ι) : (L : ℂ) * ((x (σ i) : ℂ) - (x i : ℂ)) = (h i : ℂ) := by
      have hu : (L : ℝ) * (x (σ i) - x i) = h i := by
        unfold x
        rw [← sub_div, hs]
        field_simp
      exact_mod_cast hu
    funext i
    cases i with
    | inl i => simpa [e, f, sub_eq_add_neg] using heq i
    | inr i => simpa [e, f, sub_eq_add_neg, add_comm] using heq i

end SynchronousBinary.Tsirelson.Threshold
