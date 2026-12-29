import SynchronousBinary.Tsirelson.RecoveryMoments

/-! The two spectral grids, the row equations (6.4), and the symmetrization
leading to (6.5). We sum over ordered pairs throughout. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Index (m : ℕ) := Fin m × Fin m
variable {m : ℕ}

def offset (k : Fin m) : ℝ := ((k.val : ℝ)+1)/(2*m)

theorem offset_pos (k : Fin m) : 0 < offset k := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt k.isLt
  unfold offset
  positivity

theorem offset_le (k : Fin m) : offset k ≤ 1/2 := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt k.isLt
  have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  unfold offset
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem offset_mono : StrictMono (offset (m := m)) := by
  intro i j h
  have hm : 0 < m := (Nat.zero_le _).trans_lt i.isLt
  exact div_lt_div_of_pos_right
    (add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from h)) _) (by positivity)

def location (δ : ℝ) (u : Index m) : ℝ := u.1.val + δ * offset u.2

def gap (δ : ℝ) (u v : Index m) : ℝ :=
  (u.1.val : ℝ) - v.1.val + δ * (offset u.2 - offset v.2)

theorem gap_eq (δ : ℝ) (u v : Index m) :
    gap δ u v = location δ u - location δ v := by
  unfold gap location
  ring

theorem gap_ne {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1)
    (u v : Index m) (h : u ≠ v) : gap δ u v ≠ 0 := by
  rw [gap_eq, sub_ne_zero]
  unfold location
  intro he
  have hbound (k : Fin m) : 0 < δ * offset k ∧ δ * offset k ≤ 1/2 :=
    ⟨mul_pos hδ (offset_pos k),
      (mul_le_of_le_one_left (offset_pos k).le hle).trans (offset_le k)⟩
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hle' : (u.1.val : ℝ) + 1 ≤ v.1.val := by
      exact_mod_cast (show u.1.val + 1 ≤ v.1.val from hlt)
    linarith [(hbound u.2).2, (hbound v.2).1]
  · rw [heq] at he
    exact h (Prod.ext heq (offset_mono.injective (mul_left_cancel₀ hδ.ne' (add_left_cancel he))))
  · have hle' : (v.1.val : ℝ) + 1 ≤ u.1.val := by
      exact_mod_cast (show v.1.val + 1 ≤ u.1.val from hgt)
    linarith [(hbound v.2).2, (hbound u.2).1]

/-- At the first limit the two second-order contributions add. The diagonal
terms can be included since Lean's inverse at zero is zero. -/
def Rows (δ : ℝ) (L : Moments (Index m)) : Prop :=
  ∀ u, (∑ v, ((gap 1 u v)⁻¹ + (gap δ u v)⁻¹) * L u v) = 0

/-- `deficit` is nonnegative on the diagonal blocks. -/
def deficit (L : Moments (Index m)) (u v : Index m) : ℝ :=
  if u.1 = v.1 then -L u v else 0

def cross (δ : ℝ) (L : Moments (Index m)) (u v : Index m) : ℝ :=
  if u.1 = v.1 then 0 else (offset u.2 - offset v.2) / gap δ u v * L u v

def crossSum (δ : ℝ) (L : Moments (Index m)) : ℝ :=
  ∑ u, ∑ v, cross δ L u v

private theorem symmetrize {I : Type} [Fintype I] (a : I → ℝ) (B : Moments I)
    (hs : ∀ u v, B v u = -B u v) (hr : ∀ u, ∑ v, B u v = 0) :
    ∑ u, ∑ v, (a u - a v) * B u v = 0 := by
  have ha : ∑ u, ∑ v, a u * B u v = 0 := by
    simp only [← Finset.mul_sum,hr,mul_zero,Finset.sum_const_zero]
  have hb : ∑ u, ∑ v, a v * B u v = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h : ∑ u, B u v = 0 := by
      simpa only [hs v,Finset.sum_neg_distrib,neg_zero] using congrArg Neg.neg (hr v)
    rw [h,mul_zero]
  simp only [sub_mul,Finset.sum_sub_distrib,ha,hb,sub_zero]

/-- Identity (6.5), with all within-block terms placed on the left. -/
theorem spacing_identity {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1)
    (L : Moments (Index m)) (hs : ∀ u v, L u v = L v u) (hd : ∀ u, L u u = 0)
    (ht : ∑ u, ∑ v, L u v = 0) (hr : Rows δ L) :
    (∑ u, ∑ v, deficit L u v / δ) = crossSum δ L := by
  let B : Moments (Index m) := fun u v => ((gap 1 u v)⁻¹ + (gap δ u v)⁻¹) * L u v
  have hanti (u v : Index m) : B v u = -B u v := by
    unfold B
    rw [hs v u, gap_eq, gap_eq, gap_eq, gap_eq, ← neg_sub (location 1 u),
      ← neg_sub (location δ u), inv_neg, inv_neg]
    ring
  have hsum := symmetrize (location 1) B hanti hr
  have hentry (u v : Index m) :
      (location 1 u - location 1 v) * B u v - 2 * L u v =
      (1 - δ) * (cross δ L u v - deficit L u v / δ) := by
    rw [← gap_eq]
    unfold B cross deficit
    by_cases huv : u = v
    · subst v; simp [hd]
    have ha := gap_ne zero_lt_one le_rfl u v huv
    have hb := gap_ne hδ hlt.le u v huv
    have he : gap 1 u v = gap δ u v + (1 - δ) * (offset u.2 - offset v.2) := by
      unfold gap
      ring
    split
    next heq =>
      have eg : gap δ u v = δ * gap 1 u v := by simp [gap,heq]
      rw [eg]
      field_simp
      ring
    next =>
      field_simp [ha,hb]
      rw [he]
      ring
  have h := congrArg (fun f : Moments (Index m) => ∑ u, ∑ v, f u v)
    (funext fun u => funext fun v => hentry u v)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, ht, mul_zero, sub_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hlt.ne'))).symm

end SynchronousBinary.Tsirelson.Recovery
