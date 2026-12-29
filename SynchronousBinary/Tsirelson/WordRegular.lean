import SynchronousBinary.Tsirelson.WordPenalty

/-! The finite score left after the divergent penalties are discarded. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Level Filter Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ι → ℕ}
  {C : ι → ι → ℝ} {t w : ι → ℝ} {f x : Pos m → ℝ} {M R : Moments (Pos m)}

def oriented (C : ι → ι → ℝ) (t : ι → ℝ) (u v : Pos m) : ℝ :=
  if u.2.val = v.2.val then if u.1 < v.1 then C u.1 v.1 else 0
  else if v.2.val < u.2.val then t u.1 else 0

omit [Fintype ι] in
lemma pair_oriented (hs : ∀ i j, C i j = C j i) (u v : Pos m) :
    pair C t u v = oriented C t u v + oriented C t v u := by
  unfold pair oriented
  rcases lt_trichotomy u.2.val v.2.val with h|h|h
  · simp [h,h.ne,h.ne',not_lt.mpr h.le]
  · rcases lt_trichotomy u.1 v.1 with hl|he|hl
    · simp [h,hl.ne,hl,not_lt.mpr hl.le]
    · simp [h,he]
    · simp [h,hl.ne',hl,not_lt.mpr hl.le,hs u.1 v.1]
  · simp [h,h.ne,h.ne',not_lt.mpr h.le]

lemma price_rec (i : ι)
    (h : ∀ k : ℕ, ∀ hk : k < m i,
      f ⟨i, ⟨k+1, by omega⟩⟩ - f ⟨i, ⟨k, by omega⟩⟩ =
        w i + ∑ j ∈ univ.erase i, step m C t i j k) (k : Fin (m i+1)) :
    price C t w 0 f ⟨i,k⟩ = f ⟨i,k⟩ := by
  rcases k with ⟨k,hk⟩
  induction k with
  | zero => simp [price]
  | succ k ih =>
    have hi := ih (by omega)
    simp only [price] at hi ⊢
    rw [sum_range_succ,slope,zero_mul,add_zero]
    linarith only [hi,h k (by omega)]


theorem regular_limit (hs : ∀ i j, C i j = C j i)
    (hs' : ∀ u v, M u v = M v u) (hx : ∀ u, M u u = x u)
    (hf : ∀ u, price C t w 0 f u = f u ∨ x u = 0) :
    regular C t w 0 f x M R = 2 * posScore m C t f M := by
  have hl : (∑ u, 2 * price C t w 0 f u * x u) = 2 * ∑ u, f u * M u u := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [hx,mul_assoc]
    rcases hf u with h|h <;> rw [h]
    simp
  have ha : (∑ u, ∑ v, oriented C t v u * M u v) =
      ∑ u, ∑ v, oriented C t u v * M u v := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs' j i]
  unfold regular
  rw [hl]
  simp only [zero_mul,zero_add,sum_const_zero,add_zero,pair_oriented hs,add_mul,
    sum_add_distrib,ha]
  change _ = 2 * (∑ u, (f u * M u u + ∑ v, oriented C t u v * M u v))
  rw [sum_add_distrib]
  ring

variable {J : Type*} {l : Filter J}
  {C' : J → ι → ι → ℝ} {t' w' : J → ι → ℝ}
  {b : ℝ} {b' : J → ℝ} {x' : J → Pos m → ℝ} {M' R' : J → Moments (Pos m)}


theorem regular_tendsto
    (hc : ∀ i j, Tendsto (fun n => C' n i j) l (𝓝 (C i j)))
    (ht : ∀ i, Tendsto (fun n => t' n i) l (𝓝 (t i)))
    (hw : ∀ i, Tendsto (fun n => w' n i) l (𝓝 (w i)))
    (hb : Tendsto b' l (𝓝 b))
    (hx : ∀ i, Tendsto (fun n => x' n i) l (𝓝 (x i)))
    (hm : ∀ i j, Tendsto (fun n => M' n i j) l (𝓝 (M i j)))
    (hr : ∀ i j, Tendsto (fun n => R' n i j) l (𝓝 (R i j))) :
    Tendsto (fun n => regular (C' n) (t' n) (w' n) (b' n) f (x' n) (M' n) (R' n))
      l (𝓝 (regular C t w b f x M R)) := by
  have hp (u v : Pos m) : Tendsto (fun n => pair (C' n) (t' n) u v)
      l (𝓝 (pair C t u v)) := by
    unfold pair
    split_ifs <;> first | exact tendsto_const_nhds | exact hc _ _ | exact ht _
  have hs (i j : ι) (k : ℕ) : Tendsto (fun n => step m (C' n) (t' n) i j k)
      l (𝓝 (step m C t i j k)) := by
    unfold step
    split
    · exact ((((ht i).sub (ht j)).mul_const _).add (ht i)).sub (hc i j)
    · exact tendsto_const_nhds
  have hf (u : Pos m) : Tendsto (fun n => price (C' n) (t' n) (w' n) (b' n) f u)
      l (𝓝 (price C t w b f u)) := by
    unfold price slope
    apply Tendsto.const_add
    apply tendsto_finsetSum
    intro k _
    exact ((hw u.1).add (tendsto_finsetSum _ (fun j _ => hs u.1 j k))).add (hb.mul_const _)
  unfold regular
  exact ((tendsto_finsetSum _ fun u _ => ((hf u).const_mul 2).mul (hx u)).add
    (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      ((hb.mul_const _).add (hp u v)).mul (hm u v))).add
    (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (hb.mul_const _).mul (hr u v))

theorem bad_tendsto (h : ι)
    (hx : ∀ i, Tendsto (fun n => x' n i) l (𝓝 (x i)))
    (hr : ∀ i j, Tendsto (fun n => R' n i j) l (𝓝 (R i j))) :
    Tendsto (fun n => bad h (x' n) (R' n)) l (𝓝 (bad h x R)) := by
  unfold bad
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.add _ ((hx i).sub (hr i i))
  split
  · exact (hx i).const_mul _
  · exact tendsto_const_nhds

end SynchronousBinary.Tsirelson.Word.Force
