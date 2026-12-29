import SynchronousBinary.Tsirelson.ArithmeticAvoidance

/-! Nonpolynomial meromorphic germs at infinity, and polynomials with
an irrational coefficient, take integral values on sparse sets. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

def integralValue (z : ℂ) : Prop := ∃ m : ℤ, z = m

private def diff (f : ℕ → ℂ) (a b k : ℕ) (n : ℕ) : ℂ :=
  (b : ℂ)^k * f (a*n) - (a : ℂ)^k * f (b*n)

private theorem diff_int {f : ℕ → ℂ} {a b n : ℕ} (k : ℕ)
    (h : integralValue (f (a*n)) ∧ integralValue (f (b*n))) :
    integralValue (diff f a b k n) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact ⟨(b : ℤ)^k * p - (a : ℤ)^k * q, by simp [diff,hp,hq]⟩

/-- A nonzero decaying leading Laurent term. -/
def LaurentTail (f : ℕ → ℂ) : Prop :=
  ∃ (r : ℕ) (c : ℂ), 0 < r ∧ c ≠ 0 ∧
    Tendsto (fun n : ℕ => (n : ℂ)^r * f n) atTop (𝓝 c)

theorem LaurentTail.avoid {f : ℕ → ℂ} (h : LaurentTail f) :
    ∀ᶠ n in atTop, ¬ integralValue (f n) := by
  obtain ⟨r,c,hr,hc,ht⟩ := h
  have ht' := ht.norm.div_atTop ((tendsto_pow_atTop hr.ne').comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ne hc, ht'.eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with n hn hsmall hn'
  simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_natCast] at hsmall
  have hnp : (0 : ℝ) < n := by positivity
  rw [mul_div_cancel_left₀ _ (pow_pos hnp r).ne'] at hsmall
  rintro ⟨m,hm⟩
  have hm' : m ≠ 0 := by intro hz; simp [hz,hm] at hn
  rw [hm,Complex.norm_intCast] at hsmall
  exact hsmall.not_ge (by exact_mod_cast Int.one_le_abs hm')

private theorem LaurentTail.diff_closed {f : ℕ → ℂ} (h : LaurentTail f)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k : ℕ) :
    LaurentTail (diff f a b k) := by
  obtain ⟨r,c,hr,hc,ht⟩ := h
  have hne : ((b : ℂ) ^ (k+r) - (a : ℂ) ^ (k+r)) ≠ 0 := by
    apply sub_ne_zero.mpr
    have hnat : b^(k+r) ≠ a^(k+r) := by
      rcases lt_or_gt_of_ne hab with h' | h'
      · exact (Nat.pow_lt_pow_left h' (by omega : k+r ≠ 0)).ne'
      exact (Nat.pow_lt_pow_left h' (by omega : k+r ≠ 0)).ne
    exact_mod_cast hnat
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha'' := (ht.comp (tendsto_dilate ha)).const_mul ((b : ℂ) ^ (k+r))
  have hb'' := (ht.comp (tendsto_dilate hb)).const_mul ((a : ℂ) ^ (k+r))
  have he := (ha''.sub hb'').div_const ((a : ℂ)^r * (b : ℂ)^r)
  rw [← sub_mul] at he
  refine ⟨r,_,hr,div_ne_zero (mul_ne_zero hne hc) (mul_ne_zero (pow_ne_zero _ ha')
    (pow_ne_zero _ hb')),he.congr' ?_⟩
  filter_upwards with n
  simp only [Function.comp_apply, Nat.cast_mul, diff, pow_add, mul_pow]
  field_simp

private theorem cross_pow_ne {a b k r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hkr : k ≠ r) : b^k * a^r ≠ a^k * b^r := by
  have h (k r : ℕ) (hk : r < k) : b^k * a^r ≠ a^k * b^r := by
    let l := k-r-1
    have hkl : k = r+(l+1) := by omega
    intro he
    rw [hkl,pow_add b r (l+1),pow_add a r (l+1)] at he
    have he' : a^r * b^r * b^(l + 1) = a^r * b^r * a^(l + 1) := by
      calc
        _ = b^r * b^(l+1) * a^r := by ring
        _ = a^r * a^(l+1) * b^r := he
        _ = _ := by ring
    have he'' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a^r * b^r) he'
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact (Nat.pow_lt_pow_left h' (Nat.succ_ne_zero l)).ne' he''
    exact (Nat.pow_lt_pow_left h' (Nat.succ_ne_zero l)).ne he''
  rcases lt_or_gt_of_ne hkr with h' | h'
  · rw [mul_comm, mul_comm (a^k)]
    exact (h r k h').symm
  exact h k r h'

def nonrational (c : ℂ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ¬ integralValue ((m : ℂ) * c)

private def obstacle (s : Finset ℕ) (t : ℕ → ℂ) : Prop :=
  LaurentTail t ∨ ∃ (r : ℕ) (c : ℂ), r ∉ s ∧ nonrational c ∧ ∀ n, t n = c * (n : ℂ)^r

private theorem obstacle.avoid {s : Finset ℕ} {t : ℕ → ℂ} (h : obstacle s t) :
    ∀ᶠ n in atTop, ¬ integralValue (t n) := by
  rcases h with h | ⟨r,c,_,hc,ht⟩
  · exact h.avoid
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [ht,mul_comm]
  simpa only [Int.cast_pow,Int.cast_natCast] using hc ((n : ℤ)^r) (by positivity)

private theorem obstacle.diff_closed {s : Finset ℕ} {t : ℕ → ℂ} (h : obstacle s t)
    {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hk : k ∈ s) :
    obstacle (s.erase k) (diff t a b k) := by
  rcases h with h | ⟨r,c,hr,hc,ht⟩
  · exact .inl (h.diff_closed ha hb hab k)
  let m : ℤ := (b : ℤ)^k * a^r - (a : ℤ)^k * b^r
  have hm : m ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast cross_pow_ne ha hb hab (show k ≠ r from fun he => hr (he ▸ hk))
  refine .inr ⟨r, (m : ℂ) * c, fun h => hr (Finset.mem_of_mem_erase h), ?_, ?_⟩
  · intro p hp
    simpa only [Int.cast_mul, mul_assoc] using hc (p*m) (mul_ne_zero hp hm)
  · intro n
    simp only [diff,ht,m,Nat.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      mul_pow]
    ring

private theorem sparse_expansion (s : Finset ℕ) (f t : ℕ → ℂ) (c : ℕ → ℂ)
    (ht : obstacle s t)
    (he : ∀ᶠ n in atTop, f n = (∑ j ∈ s, c j * (n : ℂ)^j) + t n) :
    Sparse s.card (fun n => integralValue (f n)) := by
  induction s using Finset.induction_on generalizing f t c with
  | empty =>
    rw [Finset.card_empty,Sparse]
    filter_upwards [ht.avoid,he] with n hn h
    simpa only [h,Finset.sum_empty,zero_add] using hn
  | @insert k s hk ih =>
    rw [Finset.card_insert_of_notMem hk]
    intro a b ha hb hab
    have ht' := ht.diff_closed ha hb hab (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hk] at ht'
    let c' (j : ℕ) := ((b : ℂ)^k * a^j - (a : ℂ)^k * b^j) * c j
    refine Sparse.subset (ih (diff f a b k) (diff t a b k) c' ht' ?_)
      (fun _ h => diff_int k h)
    filter_upwards [(tendsto_dilate ha).eventually he, (tendsto_dilate hb).eventually he]
      with n h₁ h₂
    unfold diff
    rw [h₁,h₂,Finset.sum_insert hk,Finset.sum_insert hk]
    have hs : (∑ j ∈ s, c' j * n^j) =
        (b : ℂ)^k * (∑ j ∈ s, c j * ((a*n : ℕ) : ℂ)^j) -
        (a : ℂ)^k * (∑ j ∈ s, c j * ((b*n : ℕ) : ℂ)^j) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [c', Nat.cast_mul, mul_pow]
      ring
    rw [hs,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow]
    ring

/-- Obstruction in one coefficient of a putative monic factor. The first
alternative applies to nonpolynomial germs. The second singles out one
irrational coefficient in a polynomial germ. -/
def LaurentObstruction (f : ℕ → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℂ) (t : ℕ → ℂ),
    (LaurentTail t ∨ ∃ (r : ℕ) (v : ℂ), r ∉ s ∧ nonrational v ∧ ∀ n, t n = v * (n : ℂ)^r) ∧
    ∀ᶠ n in atTop, f n = (∑ j ∈ s, c j * (n : ℂ)^j) + t n

theorem LaurentObstruction.sparse {f : ℕ → ℂ} (h : LaurentObstruction f) :
    ∃ k, Sparse k (fun n => integralValue (f n)) := by
  obtain ⟨s,c,t,ht,he⟩ := h
  exact ⟨_,sparse_expansion s f t c ht he⟩

/-- Avoid all integral specializations simultaneously. -/
theorem avoid_laurent {ι : Type*} [Fintype ι] (F : ι → ℕ → ℂ)
    (hF : ∀ i, LaurentObstruction (F i)) (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧ ∀ i, ¬ integralValue (F i n) :=
  Sparse.avoid_finite (fun i n => integralValue (F i n)) (fun i => (hF i).sparse) r m hm

end SynchronousBinary.Tsirelson.Word
