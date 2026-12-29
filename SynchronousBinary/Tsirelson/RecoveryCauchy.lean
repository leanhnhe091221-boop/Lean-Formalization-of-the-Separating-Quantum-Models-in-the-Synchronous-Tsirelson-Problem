import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of pairings in Proposition 6.1

We prove the independence of the averaged Cauchy columns and the constant
column by testing the left kernel. Each zero average supplies a zero of a
single rational function on the corresponding interval. Eliminating one pole
and one zero at a time avoids the determinant expansion and its sign cases.
-/
namespace SynchronousBinary.Tsirelson
open Finset Matrix

private lemma cauchy_kernel_zero {ι : Type*} [DecidableEq ι]
    {x y : ι → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (X Y : Finset ι) (hcard : X.card = Y.card + 1)
    (hd : ∀ k ∈ X, ∀ j ∈ Y, x k - y j ≠ 0)
    (E : ι → ℝ) (hs : ∑ k ∈ X, E k = 0)
    (hz : ∀ j ∈ Y, ∑ k ∈ X, E k / (x k - y j) = 0) :
    ∀ k ∈ X, E k = 0 := by
  induction X using Finset.induction_on generalizing Y E with
  | empty => simp
  | @insert a X ha ih =>
    rw [card_insert_of_notMem ha] at hcard
    have heq : X.card = Y.card := Nat.succ.inj hcard
    have htail : ∀ k ∈ X, E k = 0 := by
      by_cases hem : Y = ∅
      · have : X = ∅ := card_eq_zero.mp (by simp [heq, hem])
        simp [this]
      obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hem
      let F (k : ι) := E k * (x a - x k) / (x k - y b)
      have hFa : F a = 0 := by simp [F]
      have hsum : ∑ k ∈ X, F k = 0 := by
        calc
          _ = ∑ k ∈ insert a X, F k := by rw [sum_insert ha, hFa, zero_add]
          _ = (x a - y b) * (∑ k ∈ insert a X, E k / (x k - y b)) -
              ∑ k ∈ insert a X, E k := by
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun k hk => ?_
            dsimp [F]
            field_simp [hd k hk b hb]
            ring
          _ = 0 := by rw [hz b hb, hs, mul_zero, sub_zero]
      have hzeros (j : ι) (hj : j ∈ Y.erase b) : ∑ k ∈ X, F k / (x k - y j) = 0 := by
        have hjb := sub_ne_zero.mpr (hy.ne (ne_of_mem_erase hj))
        have hj' := mem_of_mem_erase hj
        apply mul_left_cancel₀ hjb
        calc
          _ = (y j - y b) * (∑ k ∈ insert a X, F k / (x k - y j)) := by
            rw [sum_insert ha, hFa, zero_div, zero_add]
          _ = (x a - y j) * (∑ k ∈ insert a X, E k / (x k - y j)) -
              (x a - y b) * (∑ k ∈ insert a X, E k / (x k - y b)) := by
            rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun k hk => ?_
            dsimp [F]
            field_simp [hd k hk b hb, hd k hk j hj']
            ring
          _ = _ := by rw [hz j hj', hz b hb]; ring
      have hcard' : X.card = (Y.erase b).card + 1 := by
        rw [heq, card_erase_of_mem hb, Nat.sub_add_cancel (card_pos.mpr ⟨b,hb⟩)]
      have hF := ih (Y.erase b) hcard' (fun k hk j hj =>
        hd k (mem_insert_of_mem hk) j (mem_of_mem_erase hj)) F hsum hzeros
      intro k hk
      have hden := hd k (mem_insert_of_mem hk) b hb
      have hnum : x a - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (by
        intro h
        exact ha (h.symm ▸ hk)))
      have he : E k * (x a - x k) = 0 := by
        simpa only [zero_mul] using (div_eq_iff hden).mp (hF k hk)
      exact (mul_eq_zero.mp he).resolve_right hnum
    rw [sum_insert ha, sum_eq_zero htail, add_zero] at hs
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hs
    · exact htail k hk


private lemma zero_of_sample_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ℝ} (hI : IsPreconnected I) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (u : ι → ℝ) (hu : ∀ k, u k ∈ I) (hs : (∑ k, f (u k)) = 0) :
    ∃ y ∈ I, f y = 0 := by
  have hle : ∃ a, f (u a) ≤ 0 := by
    by_contra h
    have hpos : 0 < ∑ k, f (u k) :=
      sum_pos (fun k _ => lt_of_not_ge (fun hk => h ⟨k,hk⟩)) univ_nonempty
    exact hpos.ne hs.symm
  have hge : ∃ b, 0 ≤ f (u b) := by
    by_contra h
    have hneg : (∑ k, f (u k)) < 0 :=
      sum_neg (fun k _ => lt_of_not_ge (fun hk => h ⟨k,hk⟩)) univ_nonempty
    exact hneg.ne hs
  obtain ⟨a,ha⟩ := hle
  obtain ⟨b,hb⟩ := hge
  exact hI.intermediate_value (hu a) (hu b) hf ⟨ha,hb⟩

/-- Independence of the constant column and Cauchy columns averaged over
disjoint intervals. The poles are distinct and lie in the omitted interval. -/
theorem recover_cauchy_intervals {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (I : ι → Set ℝ) (hI : ∀ j, IsPreconnected (I j))
    (hdis : ∀ j k, j ≠ k → ∀ z ∈ I j, z ∉ I k)
    (i : ι) (x : ι → ℝ) (hx : Function.Injective x) (hxi : ∀ k, x k ∈ I i)
    (u : ι → κ → ℝ) (hu : ∀ j l, u j l ∈ I j)
    (D : ι → ℝ) (hii : D i = 0) (C : ℝ)
    (h : ∀ k, (∑ j, (∑ l, (x k - u j l)⁻¹) * D j) = C) :
    ∀ j, D j = 0 := by
  classical
  let M : Matrix ι ι ℝ := Matrix.of fun k j =>
    if j = i then 1 else ∑ l, (x k - u j l)⁻¹
  let V : ι → ℝ := fun j => if j = i then -C else D j
  have hV : M *ᵥ V = 0 := by
    funext k
    change ∑ j, M k j * V j = (0 : ℝ)
    calc
      _ = ∑ j, ((if j = i then -C else 0) + (∑ l, (x k - u j l)⁻¹) * D j) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · simp [M, V, hj, hii]
        · simp [M, V, hj]
      _ = 0 := by rw [sum_add_distrib, h k]; simp
  have hzero : V = 0 := by
    by_contra hn
    have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨V,hn,hV⟩
    obtain ⟨E,hE,hEM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hcol (j : ι) : ∑ k, E k * M k j = 0 := congrFun hEM j
    have hsum : ∑ k, E k = 0 := by simpa [M] using hcol i
    let f (z : ℝ) := ∑ k, E k / (x k - z)
    have hpoint (j : ι) : ∃ y ∈ I j, j ≠ i → f y = 0 := by
      by_cases hji : j = i
      · exact ⟨u j (Classical.arbitrary κ), hu _ _, fun hj => (hj hji).elim⟩
      have hc : ContinuousOn f (I j) := by
        apply continuousOn_finsetSum
        intro k _
        exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun z hz => sub_ne_zero.mpr (fun he =>
            hdis i j (Ne.symm hji) (x k) (hxi k) (he.symm ▸ hz)))
      have hs : ∑ l, f (u j l) = 0 := by
        unfold f
        rw [sum_comm]
        simpa only [M, Matrix.of_apply, if_neg hji, mul_sum, div_eq_mul_inv] using hcol j
      obtain ⟨y, hy, hf⟩ := zero_of_sample_sum (hI j) hc (u j) (hu j) hs
      exact ⟨y,hy,fun _ => hf⟩
    choose y hy hf using hpoint
    have hinj : Function.Injective y := by
      intro j k e
      by_contra hne
      exact hdis j k hne _ (hy j) (e.symm ▸ hy k)
    have hcard : (univ : Finset ι).card = (univ.erase i).card + 1 := by
      rw [card_erase_of_mem (mem_univ i), Nat.sub_add_cancel (card_pos.mpr ⟨i,mem_univ i⟩)]
    have hd (k : ι) (_ : k ∈ univ) (j : ι) (hj : j ∈ univ.erase i) :
        x k - y j ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      exact hdis i j (ne_of_mem_erase hj).symm _ (hxi k) (e.symm ▸ hy j)
    have he := cauchy_kernel_zero hx hinj univ (univ.erase i) hcard hd E hsum
      (fun j hj => hf j (ne_of_mem_erase hj))
    exact hE (funext fun k => he k (mem_univ k))
  intro j
  by_cases hj : j = i
  · exact hj.symm ▸ hii
  · simpa [V, hj] using congrFun hzero j


/-- Final linear system of Proposition 6.1. The term independent of the copy
index is absorbed into the scalar right-hand side. -/
theorem recover_cauchy {m : ℕ} [NeZero m] (s : Fin m → ℝ) (hs : StrictMono s)
    (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2) (i : Fin m)
    (D : Fin m → ℝ) (hii : D i = 0) (C : ℝ)
    (h : ∀ k, (∑ j, ∑ l, (((i.val:ℝ) - j.val + (s k - s l))⁻¹ * D j)) = C) :
    ∀ j, D j = 0 := by
  let I (j : Fin m) := Set.Icc (j.val : ℝ) (j.val + 1/2 : ℝ)
  have hd (j k : Fin m) (hjk : j ≠ k) (z : ℝ) (hj : z ∈ I j) (hk : z ∈ I k) :
      False := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : (j.val : ℝ) + 1 ≤ k.val := by
        exact_mod_cast (show j.val + 1 ≤ k.val from hlt)
      linarith [hj.2, hk.1]
    · have hle : (k.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show k.val + 1 ≤ j.val from hgt)
      linarith [hk.2, hj.1]
  let u (j l : Fin m) := (j.val : ℝ) + s l
  have hu (j l : Fin m) : u j l ∈ I j :=
    ⟨le_add_of_nonneg_right (hlo l).le, add_le_add_right (hhi l) _⟩
  have hx : Function.Injective (u i) := fun _ _ he => hs.injective (add_left_cancel he)
  apply recover_cauchy_intervals I (fun _ => isPreconnected_Icc) hd i (u i) hx
    (hu i) u hu D hii C
  intro k
  rw [← h k]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [show u i k - u j l = (i.val : ℝ) - j.val + (s k - s l) by dsimp [u]; ring]

end SynchronousBinary.Tsirelson
