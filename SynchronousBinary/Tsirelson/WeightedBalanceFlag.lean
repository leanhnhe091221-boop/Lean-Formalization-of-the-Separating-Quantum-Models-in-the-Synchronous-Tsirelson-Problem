import SynchronousBinary.Tsirelson.HornFlagMinor

/-! Simultaneous selection of nonvanishing minors for all decreasing
logarithms of singular values, using the subspace dimension inequalities. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module Finset
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type} [Fintype I] {d : ℕ}

namespace Flag

/-- A bounded decreasing list is the constant upper bound minus a
nonnegative combination of tail indicators of total mass at most twice
the bound. This formulation also works for an empty list. -/
theorem decompose (x : Fin d → ℝ) (r : ℝ) (hx : Antitone x) (hr : 0 ≤ r)
    (hb : ∀ j, |x j| ≤ r) :
    ∃ y : Fin d → ℝ, (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ 2*r ∧
      ∀ j, x j = r - ∑ k, if k ≤ j then y k else 0 := by
  let f := fun t : ℕ => if t = 0 then r else if h : t-1 < d then x ⟨t-1,h⟩ else -r
  have h0 : f 0 = r := by simp [f]
  have h1 (j : Fin d) : f (j.val+1) = x j := by simp [f,j.isLt]
  refine ⟨fun j => f j.val - f (j.val+1),?_,?_,?_⟩
  · intro j
    dsimp only
    rw [h1,sub_nonneg]
    by_cases hj : j.val = 0
    · rw [hj,h0]; exact (abs_le.mp (hb j)).2
    have h : j.val-1 < d := by omega
    rw [show f j.val = x ⟨j.val-1,h⟩ by simp [f,hj,h]]
    exact hx (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
  · rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)),sum_range_sub',h0]
    have h : -r ≤ f d := by
      unfold f
      split
      · linarith
      split
      · exact (abs_le.mp (hb _)).1
      · exact le_rfl
    linarith
  · intro j
    have h : (∑ k : Fin d, if k ≤ j then f k.val - f (k.val+1) else 0) =
        ∑ k ∈ range (j.val+1), (f k - f (k+1)) := by
      change (∑ k : Fin d, if k.val ≤ j.val then f k.val - f (k.val+1) else 0) = _
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j.val then f k - f (k+1) else 0),
        ← sum_filter]
      have hf : ((range d).filter (fun k => k ≤ j.val)) = range (j.val+1) := by
        ext k
        simp only [mem_filter,mem_range]
        omega
      rw [hf]
    rw [h,sum_range_sub',h0,h1,sub_sub_cancel]

theorem sum_tail {J : Type} [Fintype J] (x y : Fin d → ℝ) (r : ℝ)
    (he : ∀ j, x j = r - ∑ k, if k ≤ j then y k else 0) (s : J → Fin d) :
    ∑ j, x (s j) = Fintype.card J * r - ∑ k, y k * (tailCount s k : ℝ) := by
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,tailCount,Fintype.card_subtype]

theorem sum_minors (w : I → ℝ) (m : I → ℕ) (s : ∀ i, Fin (m i) → Fin d)
    (δ : ℝ) (hδ : 0 < δ)
    (ht : (d : ℝ) - δ ≤ ∑ i, w i * (m i : ℝ))
    (hs : ∀ k, (∑ i, w i * (tailCount (s i) k : ℝ)) ≤ (tailCount id k : ℝ) + δ)
    (x : Fin d → ℝ) (r : ℝ) (hx : Antitone x) (hr : 0 ≤ r) (hb : ∀ j, |x j| ≤ r) :
    (∑ j, x j) - 4 * δ * r ≤ ∑ i, w i * ∑ j, x (s i j) := by
  obtain ⟨y,hy,hy',he⟩ := decompose x r hx hr hb
  have hl := sum_tail x y r he id
  simp only [id_eq,Fintype.card_fin] at hl
  have h : (∑ i, w i * ∑ j, x (s i j)) =
      (∑ i, w i * (m i : ℝ)) * r - ∑ k, y k * ∑ i, w i * (tailCount (s i) k : ℝ) := by
    simp_rw [sum_tail x y r he,Fintype.card_fin,mul_sub,mul_sum]
    rw [sum_sub_distrib,sum_comm (f := fun (i : I) (k : Fin d) =>
      w i * (y k * (tailCount (s i) k : ℝ))),sum_mul]
    simp only [mul_assoc,mul_left_comm]
  have hh : (∑ k, y k * ∑ i, w i * (tailCount (s i) k : ℝ)) ≤
      (∑ k, y k * (tailCount id k : ℝ)) + (∑ k, y k) * δ := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hs k) (hy k)
  rw [h,hl]
  linarith [mul_le_mul_of_nonneg_right ht hr,
    mul_le_mul_of_nonneg_right hy' hδ.le,mul_nonneg hδ.le hr]

end Flag

theorem select_flag {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ W : Submodule ℂ H, ∑ i, w i * (finrank ℂ (V i ⊓ W : Submodule ℂ H) : ℝ) ≤
      (finrank ℂ W : ℝ) + δ)
    (ht : (finrank ℂ H : ℝ) - δ ≤ ∑ i, w i * (finrank ℂ (V i) : ℝ))
    (e : OrthonormalBasis (Fin d) ℂ H) :
    ∃ s : ∀ i, Fin (finrank ℂ (V i)) → Fin d,
      (∀ i, Function.Injective (s i)) ∧
      (∀ i, Function.Injective (fun v : V i => fun j => e.repr v.val (s i j))) ∧
      ∀ (x : Fin d → ℝ) (r : ℝ), Antitone x → 0 ≤ r → (∀ j, |x j| ≤ r) →
        (∑ j, x j) - 4 * δ * r ≤ ∑ i, w i * ∑ j, x (s i j) := by
  let C := e.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin d → ℂ))
  choose s hi hj hk using fun i => Flag.select C (V i)
  rw [finrank_eq_card_basis e.toBasis,Fintype.card_fin] at ht
  refine ⟨s,hi,hj,Flag.sum_minors w _ s δ hδ ht ?_⟩
  intro k
  refine le_trans (b := ∑ i, w i * (finrank ℂ (V i ⊓ Flag.tail C k : Submodule ℂ H) : ℝ)) ?_
    ((hs _).trans (add_le_add_left ?_ _))
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hk i k) (hw i)
  · exact_mod_cast Flag.tail_finrank C k

end SynchronousBinary.Tsirelson.Weighted.Balance
