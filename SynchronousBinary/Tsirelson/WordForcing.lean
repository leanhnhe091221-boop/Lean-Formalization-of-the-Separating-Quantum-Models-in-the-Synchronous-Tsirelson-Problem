import SynchronousBinary.Tsirelson.WordPositionCount

/-! Exact row and diagonal adjustments for §10.4 at finite word lengths.
The unbounded terms are separated before any limit is taken. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Level

variable {ι : Type*} {m : ι → ℕ}

/-- The symmetric coefficient of an unordered pair in (10.9). -/
def pair [DecidableEq ι] (C : ι → ι → ℝ) (t : ι → ℝ) (u v : Pos m) : ℝ :=
  if u.2.val = v.2.val then if u.1 = v.1 then 0 else C u.1 v.1
  else if u.2.val < v.2.val then t v.1 else t u.1

def adj (T : ℝ) (z : ι → ℝ) (g i : ι) : ℝ := z i - (z g + T)/2

def square (D : Option ι → Option ι → ℝ) (T : ℝ) (z : ι → ℝ) (g i : ι) :=
  D (some i) (some i) - 2*adj T z g i

structure Coeff (D : Option ι → Option ι → ℝ) (T : ℝ) (z : ι → ℝ)
    (g : ι) (C : ι → ι → ℝ) (t : ι → ℝ) : Prop where
  symm : ∀ i j, D i j = D j i
  letter : ∀ i, D (some i) none + T = z i
  cross : ∀ i j, i ≠ j → D (some i) (some j) + T - z i - z j + z g = C i j
  time : ∀ i, z g - z i = t i

variable [DecidableEq ι] {D : Option ι → Option ι → ℝ} {T : ℝ} {z : ι → ℝ}
  {g : ι} {C : ι → ι → ℝ} {t : ι → ℝ}

lemma Coeff.interaction (hc : Coeff D T z g C t) (u v : Pos m) :
    B D u v = D none none * ↑(min u.2.val v.2.val) + pair C t u v +
      (adj T z g u.1 + adj T z g v.1) + (if u = v then square D T z g u.1 else 0) := by
  unfold B pairCost pair square adj
  by_cases h : u = v
  · subst v; simp; ring
  rw [if_neg h]
  by_cases h₀ : u.2.val = v.2.val
  · have hn : u.1 ≠ v.1 := by
      rcases u with ⟨i,k⟩
      rcases v with ⟨j,l⟩
      intro he
      change i = j at he
      subst j
      exact h (by rw [Fin.ext (show k.val = l.val from h₀)])
    rw [if_pos h₀,if_pos h₀,if_neg hn,← hc.cross _ _ hn]
    ring
  rw [if_neg h₀,if_neg h₀]
  split
  · rw [← hc.time,← hc.letter u.1]; ring
  · rw [hc.symm none (some v.1),← hc.time,← hc.letter v.1]; ring


variable [Fintype ι]

def step (m : ι → ℕ) (C : ι → ι → ℝ) (t : ι → ℝ) (i j : ι) (k : ℕ) : ℝ :=
  if k < m j then (t i - t j)*((m j:ℝ)-k-1) + t i - C i j else 0

def slope (m : ι → ℕ) (C : ι → ι → ℝ) (t w : ι → ℝ) (b : ℝ) (i : ι) (k : ℕ) :=
  w i + (∑ j ∈ univ.erase i, step m C t i j k) +
    b * (1 - m i + ∑ j, tri (remSteps m j k))

def price (C : ι → ι → ℝ) (t w : ι → ℝ) (b : ℝ) (f : Pos m → ℝ) (u : Pos m) :=
  f ⟨u.1,0⟩ + ∑ k ∈ range u.2.val, slope m C t w b u.1 k

omit [DecidableEq ι] [Fintype ι] in
lemma Coeff.jump_step (hc : Coeff D T z g C t) (m : ι → ℕ) (i j : ι) (k : ℕ) (hne : i ≠ j) :
    jump m (fun j => D none (some j)) (fun i j => D (some i) (some j)) i j k =
      step m C t i j k := by
  rw [jump,step]
  split
  · rw [← hc.time i,← hc.time j,← hc.cross i j hne,hc.symm none,hc.symm none,
        ← hc.letter i,← hc.letter j]
    ring
  · rfl


def free (D : Option ι → Option ι → ℝ) (T : ℝ) (z : ι → ℝ) (g : ι)
    (η : ℝ) (N : ℕ) (f : Pos m → ℝ) : Option ι → ℝ
  | none => 0
  | some i => 2*(f ⟨i,0⟩ - phiAt D N (m := m) ⟨i,0⟩ - η*adj T z g i) - square D T z g i

theorem Coeff.linear (hc : Coeff D T z g C t) (w charge : ι → ℝ) (N : ℕ)
    (hw : ∀ i, 0 < m i → D none none * N - D (some i) (some i) = w i + charge i)
    (η : ℝ) (f : Pos m → ℝ) (u : Pos m) :
    free D T z g η N f (some u.1) + 2 * phiAt D N u =
      2 * price C t w (D none none) f u + 2 * u.2.val * charge u.1 -
        2*η*adj T z g u.1 - square D T z g u.1 := by
  let P := phi m N (D none none) (fun j => D none (some j)) (fun i j => D (some i) (some j))
    u.1
  have hh (k : ℕ) (hk : k ∈ range u.2.val) :
      P (k+1) - P k = slope m C t w (D none none) u.1 k + charge u.1 := by
    have hu := (mem_range.mp hk).trans_le (bound u)
    have hj := phi_difference m N (D none none) (fun j => D none (some j))
      (fun i j => D (some i) (some j)) u.1 k hu
    have hs : (∑ j ∈ univ.erase u.1, jump m (fun j => D none (some j))
        (fun i j => D (some i) (some j)) u.1 j k) =
        ∑ j ∈ univ.erase u.1, step m C t u.1 j k :=
      sum_congr rfl fun j hj => hc.jump_step m u.1 j k (mem_erase.mp hj).1.symm
    unfold P slope
    rw [hj,hs,hw _ (Nat.zero_lt_of_lt hu)]
    ring
  have h := sum_congr rfl hh
  rw [sum_range_sub,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  unfold free price
  change 2 * (f ⟨u.1,0⟩ - P 0 - η*adj T z g u.1) - square D T z g u.1 +
    2 * P u.2.val = _
  linarith only [h]


structure Valid (η : ℝ) (x : Pos m → ℝ) (M R : Moments (Pos m)) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  symm : ∀ i j, M i j = M j i
  row : ∀ i, ∑ j, M i j = η * x i
  rnonneg : ∀ i j, 0 ≤ R i j
  rrow : ∀ i, ∑ j, R i j = x i
  diag : ∀ i, M i i = R i i

def regular (C : ι → ι → ℝ) (t w : ι → ℝ) (b : ℝ) (f x : Pos m → ℝ)
    (M R : Moments (Pos m)) : ℝ :=
  (∑ u, 2 * price C t w b f u * x u) +
  (∑ u, ∑ v, (b * ↑(min u.2.val v.2.val) + pair C t u v) * M u v) +
    ∑ u, ∑ v, b * ↑(min (suffix u) (suffix v)) * R u v

def penalty (q charge : ι → ℝ) (E : Option ι → Option ι → ℝ)
    (x : Pos m → ℝ) (R : Moments (Pos m)) : ℝ :=
  (∑ u, (2 * u.2.val * charge u.1 * x u + (-q u.1) * (x u - R u u))) +
    ∑ u, ∑ v, Cstar 0 E u v * R u v


variable {η : ℝ} {x : Pos m → ℝ} {M R : Moments (Pos m)}

omit [DecidableEq ι] in
lemma Valid.adjustment (h : Valid η x M R) (r : ι → ℝ) :
    (∑ u, ∑ v, (r u.1 + r v.1) * M u v) =
      ∑ u, 2*η*r u.1*x u := by
  have hh : (∑ u, ∑ v, r v.1 * M u v) = ∑ u, ∑ v, r u.1 * M u v := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
  simp only [add_mul,sum_add_distrib,hh]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum,h.row]
  ring

lemma Valid.squares (h : Valid η x M R) (q : ι → ℝ) :
    (∑ u, ∑ v, (if u = v then q u.1 else 0) * M u v) = ∑ u, q u.1 * R u u := by
  simp [ite_mul,h.diag]

theorem separate (hc : Coeff D T z g C t) (w charge : ι → ℝ) (N : ℕ)
    (hw : ∀ i, 0 < m i → D none none * N - D (some i) (some i) = w i + charge i)
    (E : Option ι → Option ι → ℝ) (f : Pos m → ℝ) (h : Valid η x M R) :
    positionObjective D E N (free D T z g η N f) x M R =
      regular C t w (D none none) f x M R +
        penalty (square D T z g) charge E x R := by
  have he (u v : Pos m) : Cstar (D none none) E u v =
      D none none * ↑(min (suffix u) (suffix v)) + Cstar 0 E u v := by
    simp [Cstar,pairCost]
  have hl := hc.linear w charge N hw η f
  unfold positionObjective regular penalty
  simp only [hl,hc.interaction,he,add_mul,sub_mul,mul_sub,neg_mul,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib,h.squares]
  have hr := h.adjustment (adj T z g)
  simp only [add_mul,sum_add_distrib] at hr
  linarith only [hr]

end SynchronousBinary.Tsirelson.Word.Force
