import SynchronousBinary.Tsirelson.WeightedOdd

/-! Eliminating two consecutive vertices from an odd cycle. The Schur
complement argument is proved directly for noncommuting source and target
tuples, with a positivity hypothesis only on star-squares. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable {n : ℕ}

def fill (x y : A) : A := ((1/3 : ℝ):ℂ) • y - ((2/3 : ℝ):ℂ) • x

theorem fill_sa [StarModule ℂ A] {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    IsSelfAdjoint (fill x y) := by
  change star (fill x y) = _
  simp only [fill, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, hx.star_eq, hy.star_eq]

def sq (τ : State A) (x : A) := (τ.val (x*x)).re

theorem sq_nonnegative (τ : State A) {x : A} (h : IsSelfAdjoint x) : 0 ≤ sq τ x := by
  have h' := τ.positive x
  rw [h.star_eq] at h'
  exact h'

def residual (τ : State A) (x u v y : A) :=
  sq τ (u - fill x y) + sq τ (v - fill y x) + sq τ ((u - fill x y) + (v - fill y x))

theorem residual_nonnegative [StarModule ℂ A] (τ : State A) {x u v y : A}
    (hx : IsSelfAdjoint x) (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v) (hy : IsSelfAdjoint y) :
    0 ≤ residual τ x u v y := by
  have hp := hu.sub (fill_sa hx hy)
  have hq := hv.sub (fill_sa hy hx)
  exact add_nonneg (add_nonneg (sq_nonnegative τ hp) (sq_nonnegative τ hq))
    (sq_nonnegative τ (hp.add hq))

theorem residual_min (τ : State A) (x y : A) : residual τ x (fill x y) (fill y x) y = 0 := by
  simp [residual, sq]

set_option maxHeartbeats 1000000 in
theorem completion (τ : State A) (x u v y : A) :
    (τ.val (x*u)).re + (τ.val (u*v)).re + (τ.val (v*y)).re + sq τ u + sq τ v +
      (sq τ x + sq τ y)/3 =
    (1/3)*(τ.val (x*y)).re + residual τ x u v y / 2 := by
  simp only [residual, sq, fill, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, map_sub, map_add, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.add_re, Complex.sub_re, τ.cyclic u x, τ.cyclic v x, τ.cyclic y x,
    τ.cyclic v u, τ.cyclic y u, τ.cyclic y v]
  ring

def reduced (n : ℕ) (i : Fin (n+1)) : ℝ := if i = Fin.last n then 1/3 else 1
def dropTwo (X : Fin (n+3) → A) (i : Fin (n+1)) := X i.succ.succ

theorem next (i : Fin n) : i.castSucc + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by simp)]
  rfl

theorem wrap : Fin.last n + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero]
  cases n
  · simp
  · rw [Nat.mod_eq_of_lt (show 1 < _ + 1 + 1 by omega), Nat.mod_self]

theorem split_cycle (τ : State A) (X : Fin (n+3) → A) :
    cost τ.val (fun _ => 1) X + sq τ (X 0) + sq τ (X 1) +
      (sq τ (dropTwo X (Fin.last n)) + sq τ (dropTwo X 0))/3 =
    cost τ.val (reduced n) (dropTwo X) +
      residual τ (dropTwo X (Fin.last n)) (X 0) (X 1) (dropTwo X 0) / 2 := by
  have hh := completion τ (dropTwo X (Fin.last n)) (X 0) (X 1) (dropTwo X 0)
  have h1 : (1:Fin (n+3)) + 1 = (0 : Fin (n+1)).succ.succ := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n+3 by omega),
      Nat.mod_eq_of_lt (show 2 < n+3 by omega)]
  have ha (i : Fin n) : i.castSucc.succ.succ + 1 = i.succ.succ.succ := by
    rw [Fin.succ_castSucc, Fin.succ_castSucc, next]
  have hb (i : Fin n) : reduced n i.castSucc = 1 :=
    if_neg (Fin.castSucc_ne_last i)
  unfold cost
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
    (fun i : Fin (n+1) => reduced n i * (τ.val (dropTwo X i * dropTwo X (i+1))).re)]
  simp only [dropTwo, one_mul, zero_add, Fin.succ_zero_eq_one, Fin.succ_last, wrap, hb,
    show reduced n (Fin.last n) = 1/3 by simp [reduced], ha, next, h1] at *
  linarith


def insertTwo (X : Fin (n+1) → A) : Fin (n+3) → A :=
  Fin.cons (fill (X (Fin.last n)) (X 0)) (Fin.cons (fill (X 0) (X (Fin.last n))) X)

omit [StarRing A] in
theorem drop_insert (X : Fin (n+1) → A) : dropTwo (insertTwo X) = X := by
  funext i
  simp [dropTwo, insertTwo]

omit [StarRing A] in
theorem insert_zero (X : Fin (n+1) → A) :
    insertTwo X 0 = fill (X (Fin.last n)) (X 0) := rfl

omit [StarRing A] in
theorem insert_one (X : Fin (n+1) → A) :
    insertTwo X 1 = fill (X 0) (X (Fin.last n)) := by
  rw [← Fin.succ_zero_eq_one]
  simp [insertTwo]

theorem insert_sa [StarModule ℂ A] {X : Fin (n+1) → A} (h : ∀ i, IsSelfAdjoint (X i)) :
    ∀ i, IsSelfAdjoint (insertTwo X i) := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [insert_zero]
    exact fill_sa (h _) (h _)
  · rw [Fin.succ_zero_eq_one, insert_one]
    exact fill_sa (h _) (h _)
  · change IsSelfAdjoint (dropTwo (insertTwo X) k)
    rw [drop_insert]
    exact h k

def matrixState (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :
    State (MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)) where
  val := matrixUltratraceLinear d hd (hyperfilter ℕ)
  one := matrixUltratrace_one d hd _
  cyclic := matrixUltratrace_mul_comm d hd _
  positive := matrixUltratrace_gram_nonneg d hd _

/-- One step of the odd-cycle reduction, before diagonal rescaling.
The two extra variables in the source are chosen to eliminate the residual.
In the target the residual can only increase the cost. -/
theorem shorten [StarModule ℂ A] (τ : State A)
    (h : Transfers τ.val (fun _ : Fin (n+3) => 1)) :
    Transfers τ.val (reduced n) := by
  intro X hX
  obtain ⟨d, hd, Y, hY, hl, hc⟩ := h (insertTwo X) (insert_sa hX)
  let σ := matrixState d hd
  refine ⟨d, hd, dropTwo Y, fun i => hY i.succ.succ, ?_, ?_⟩
  · intro i k
    have hh := hl i.succ.succ k
    change _ = (τ.val ((dropTwo (insertTwo X) i)^k)).re at hh
    rw [drop_insert] at hh
    exact hh
  · have hsq (j : Fin (n+3)) : sq σ (Y j) = sq τ (insertTwo X j) := by
      have hh := hl j 2
      rw [pow_two, pow_two] at hh
      exact hh
    have hsq' (j : Fin (n+1)) : sq σ (dropTwo Y j) = sq τ (X j) := by
      have hh := hsq j.succ.succ
      change _ = sq τ (dropTwo (insertTwo X) j) at hh
      rw [drop_insert] at hh
      exact hh
    have hx := split_cycle τ (insertTwo X)
    rw [drop_insert, insert_zero, insert_one, residual_min] at hx
    have hy := split_cycle σ Y
    rw [hsq, hsq, hsq', hsq', insert_zero, insert_one] at hy
    have hp := residual_nonnegative σ
      (show IsSelfAdjoint (dropTwo Y (Fin.last n)) from hY _)
      (hY 0) (hY 1) (show IsSelfAdjoint (dropTwo Y 0) from hY _)
    change cost σ.val _ Y ≤ _ at hc
    change cost σ.val _ _ ≤ _
    linarith only [hx, hy, hp, hc]


theorem reduced_pos (n : ℕ) (i : Fin (n+1)) : 0 < reduced n i := by
  unfold reduced
  split_ifs <;> norm_num

theorem shorten_iterate [StarModule ℂ A] (τ : State A) (k : ℕ)
    (h : Transfers τ.val (fun _ : Fin (2*k+5) => 1)) :
    Transfers τ.val (fun _ : Fin 5 => 1) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have ho : Odd (2*k+5) := ⟨k+2, by omega⟩
    exact ih ((odd_transfer_iff ho τ.val (reduced (2*k+4)) (reduced_pos _)).mp
      (shorten (n := 2*k+4) τ h))

/-- All odd positive-weight cycles of length at least five imply the unit
five-cycle test without changing the source algebra. -/
theorem odd_to_five [StarModule ℂ A] [NeZero n] (τ : State A)
    (hn : Odd n) (h5 : 5 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : Transfers τ.val w) : Transfers τ.val (fun _ : Fin 5 => 1) := by
  have hu := (odd_transfer_iff hn τ.val w hw).mp h
  obtain ⟨k, hk⟩ := hn
  have hh : n = 2*(k-2) + 5 := by omega
  clear hk
  subst n
  exact shorten_iterate τ (k-2) hu

end SynchronousBinary.Tsirelson.Weighted
