import SynchronousBinary.Tsirelson.Weighted

/-! Section 18.1, bipartite graphs. Finite spectra are given by nested
spectral projections with nonnegative jumps above an arbitrary lower endpoint.
The output lives in the matrix quotient and preserves every marginal power. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  val : A →ₗ[ℂ] ℂ
  one : val 1 = 1
  cyclic : ∀ x y, val (x*y) = val (y*x)
  positive : ∀ x, 0 ≤ (val (star x*x)).re

def State.real (τ : State A) : PositiveTrace A where
  toAddHom := { toFun := fun x => (τ.val x).re
                map_add' := by simp
                map_zero' := by simp }
  normalized := by simp [τ.one]
  cyclic := fun x y => congrArg Complex.re (τ.cyclic x y)
  positive := τ.positive

structure Stair (A : Type*) [Ring A] [StarRing A] where
  n : ℕ
  base : ℝ
  jump : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ jump i
  P : Fin n → A
  proj : ∀ i, IsStarProjection (P i)
  nested : ∀ i j, i ≤ j → P i * P j = P j

def stairSum {n : ℕ} (a : ℝ) (r : Fin n → ℝ) (P : Fin n → A) : A :=
  (a:ℂ) • (1:A) + ∑ i, (r i:ℂ) • P i

def Stair.X (s : Stair A) := stairSum s.base s.jump s.P
def Stair.mass (s : Stair A) (τ : State A) (i : Fin s.n) := (τ.val (s.P i)).re
def Stair.Q (s : Stair A) (τ : State A) (b : Bool) (i : Fin s.n) := oriented b (s.mass τ i)
def Stair.Y (s : Stair A) (τ : State A) (b : Bool) := stairSum s.base s.jump (s.Q τ b)

theorem stairSum_sa [StarModule ℂ A] {n : ℕ} (a : ℝ) (r : Fin n → ℝ) (P : Fin n → A)
    (hP : ∀ i, IsStarProjection (P i)) : IsSelfAdjoint (stairSum a r P) := by
  change star _ = _
  simp [stairSum, star_sum, star_smul, fun i => (hP i).isSelfAdjoint.star_eq]

namespace Stair
variable (s t : Stair A) (τ : State A)

theorem X_sa [StarModule ℂ A] : IsSelfAdjoint s.X := stairSum_sa _ _ _ s.proj

theorem Y_sa (b : Bool) : IsSelfAdjoint (s.Y τ b) :=
  stairSum_sa _ _ _ (fun _ => oriented_proj _ _)

theorem mass_mem (i : Fin s.n) : s.mass τ i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := s.proj i
  have h := τ.positive (s.P i)
  have h' := τ.positive (1-s.P i)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
  rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq, map_sub,
    τ.one, Complex.sub_re, Complex.one_re] at h'
  exact ⟨h, sub_nonneg.mp h'⟩

theorem mass_anti : Antitone (s.mass τ) := by
  intro i j hij
  have h := trace_projection_product_nonneg τ.real (s.P i) (1-s.P j)
    ⟨(s.proj i).isIdempotentElem.eq, (s.proj i).isSelfAdjoint.star_eq⟩
    ⟨(s.proj j).one_sub.isIdempotentElem.eq, (s.proj j).one_sub.isSelfAdjoint.star_eq⟩
  change 0 ≤ (τ.val _).re at h
  rw [mul_sub, mul_one, s.nested i j hij, map_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

omit [Algebra ℂ A] in
theorem P_mul (i j : Fin s.n) : s.P i * s.P j = s.P (max i j) := by
  rcases le_total i j with h|h
  · rw [max_eq_right h, s.nested _ _ h]
  · have h' := congrArg star (s.nested _ _ h)
    rw [star_mul, (s.proj i).isSelfAdjoint.star_eq, (s.proj j).isSelfAdjoint.star_eq] at h'
    rw [max_eq_left h]
    exact h'

theorem Q_mul (b : Bool) (i j : Fin s.n) : s.Q τ b i * s.Q τ b j = s.Q τ b (max i j) := by
  unfold Q
  rw [oriented_mul, (s.mass_anti τ).map_max]

theorem Q_trace (b : Bool) (i : Fin s.n) : (tr (s.Q τ b i)).re = (τ.val (s.P i)).re :=
  oriented_trace b (s.mass_mem τ i)

theorem mixed_le {b c : Bool} (h : b ≠ c) (i : Fin s.n) (j : Fin t.n) :
    (tr (s.Q τ b i * t.Q τ c j)).re ≤ (τ.val (s.P i * t.P j)).re := by
  rw [Q, Q, opposite_trace h (s.mass_mem τ i) (t.mass_mem τ j)]
  have hp : Projection (s.P i) :=
    ⟨(s.proj i).isIdempotentElem.eq, (s.proj i).isSelfAdjoint.star_eq⟩
  have hq : Projection (t.P j) :=
    ⟨(t.proj j).isIdempotentElem.eq, (t.proj j).isSelfAdjoint.star_eq⟩
  refine max_le (trace_projection_product_nonneg τ.real _ _ hp hq) ?_
  have h' := trace_projection_product_nonneg τ.real _ _ hp.complement hq.complement
  change 0 ≤ (τ.val _).re at h'
  simp only [sub_mul, mul_sub, one_mul, mul_one, map_sub, Complex.sub_re, τ.one,
    Complex.one_re] at h'
  unfold mass
  linarith

/-- Induction simultaneously evaluated against the unit and each spectral cut.
The second invariant keeps the induction inside the same one-variable algebra. -/
theorem powers (b : Bool) (k : ℕ) :
    (tr ((s.Y τ b)^k)).re = (τ.val (s.X^k)).re ∧
      ∀ i, (tr (s.Q τ b i * (s.Y τ b)^k)).re = (τ.val (s.P i * s.X^k)).re := by
  induction k with
  | zero => simp only [pow_zero, tr_one, τ.one, mul_one, s.Q_trace τ b, implies_true, and_self]
  | succ k ih =>
    rw [pow_succ', pow_succ']
    generalize (s.Y τ b)^k = y at ih ⊢
    generalize s.X^k = x at ih ⊢
    constructor
    · simp only [X, Y, stairSum, add_mul, Finset.sum_mul, smul_mul_assoc, one_mul,
        map_add, map_sum, map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum,
        Complex.re_ofReal_mul, ih.1, ih.2]
    · intro i
      rw [← mul_assoc, ← mul_assoc]
      simp only [X, Y, stairSum, mul_add, Finset.mul_sum, mul_smul_comm, mul_one, add_mul,
        Finset.sum_mul, smul_mul_assoc, s.P_mul, s.Q_mul, map_add, map_sum,
        map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul, ih.2]

theorem edge_le {b c : Bool} (h : b ≠ c) :
    (tr (s.Y τ b * t.Y τ c)).re ≤ (τ.val (s.X * t.X)).re := by
  have ht := (t.powers τ c 1).1
  simp only [pow_one] at ht
  have hcut (i : Fin s.n) : (tr (s.Q τ b i * t.Y τ c)).re ≤ (τ.val (s.P i * t.X)).re := by
    simp only [X, Y, stairSum, mul_add, Finset.mul_sum, mul_smul_comm, mul_one,
      map_add, map_sum, map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum,
      Complex.re_ofReal_mul, s.Q_trace]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (s.mixed_le t τ h i j) (t.nonneg _))
  generalize t.Y τ c = y at ht hcut ⊢
  generalize t.X = x at ht hcut ⊢
  simp only [X, Y, stairSum, add_mul, Finset.sum_mul, smul_mul_assoc, one_mul,
    map_add, map_sum, map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum,
    Complex.re_ofReal_mul, ht]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hcut i) (s.nonneg _))

end Stair


/-- The same family of matrix-limit operators simultaneously improves every
edge joining opposite colours. No commutation is required in the source. -/
theorem bipartite {V E : Type*} [Fintype E] (τ : State A) (s : V → Stair A)
    (a b : E → V) (colour : V → Bool) (h : ∀ e, colour (a e) ≠ colour (b e))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ Y : V → M, (∀ v, IsSelfAdjoint (Y v)) ∧
      (∀ v (k : ℕ), (tr ((Y v)^k)).re = (τ.val ((s v).X^k)).re) ∧
      (∀ e, (tr (Y (a e) * Y (b e))).re ≤ (τ.val ((s (a e)).X * (s (b e)).X)).re) ∧
      ∑ e, w e * (tr (Y (a e) * Y (b e))).re ≤
        ∑ e, w e * (τ.val ((s (a e)).X * (s (b e)).X)).re := by
  have he e := (s (a e)).edge_le (s (b e)) τ (h e)
  exact ⟨fun v => (s v).Y τ (colour v), fun v => (s v).Y_sa τ _,
    fun v k => ((s v).powers τ _ k).1, he,
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he e) (hw e)⟩

theorem even_colouring {n : ℕ} [NeZero n] (hn : Even n) :
    ∃ colour : Fin n → Bool, ∀ i, colour i ≠ colour (i+1) := by
  have hn' := NeZero.pos n
  rcases hn with ⟨k,hk⟩
  refine ⟨fun i => decide (i.val % 2 = 0), ?_⟩
  intro i
  have h : (i+1).val = (i.val+1)%n := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hm : (i.val+1)%n = i.val+1 ∨ (i.val+1)%n = 0 := by
    rcases lt_or_eq_of_le (show i.val+1 ≤ n from i.isLt) with hlt|heq
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · right
      rw [heq, Nat.mod_self]
  simp only [h, ne_eq, decide_eq_decide]
  have hwrap : (i.val + 1) % n = 0 → i.val + 1 = n := by
    intro hh
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n)] at hh
    omega
  omega

/-- The finite-law transfer on all even cycles, with arbitrary nonnegative
edge weights. Equality of all powers records the individual laws. -/
theorem even_cycle {n : ℕ} [NeZero n] (hn : Even n) (τ : State A) (s : Fin n → Stair A)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ Y : Fin n → M, (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (tr ((Y i)^k)).re = (τ.val ((s i).X^k)).re) ∧
      ∑ i, w i * (tr (Y i * Y (i+1))).re ≤
        ∑ i, w i * (τ.val ((s i).X * (s (i+1)).X)).re := by
  obtain ⟨colour,h⟩ := even_colouring hn
  obtain ⟨Y,hy,hlaw,_,hedge⟩ := bipartite τ s id (fun i => i+1) colour h w hw
  exact ⟨Y,hy,hlaw,hedge⟩

end SynchronousBinary.Tsirelson.Weighted
