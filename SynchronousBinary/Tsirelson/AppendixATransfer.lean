import SynchronousBinary.Tsirelson.AppendixARational

/-! Two vanishing return amplitudes. The dependence of the ten-site
Jacobian on the dimension and the field scale is rational and regular at
the test point, hence this check applies in every sufficiently large dimension. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Matrix

theorem test_b {d : ℝ} (hd : d ≠ 0) (e : ℝ) : realB d (test d e) = 1/5 := by
  simp [realB,test]
  field_simp
  ring

theorem test_x {d : ℝ} (hd : d ≠ 0) (e : ℝ) (i : ℕ) :
    realX d (test d e) i = if i % 2 = 0 then (25-2*i:ℝ)/10 else (2*i-23:ℝ)/10 := by
  rw [realX,test_b hd]
  simp only [test, Matrix.cons_val_zero]
  split <;> ring

def Regular (d : ℝ) (p : P) : Prop :=
  ∀ i, realX d p i ≠ 0 ∧ realY d p i ≠ 0

theorem test_regular {d : ℝ} (hd : d ≠ 0) (e : ℝ) : Regular d (test d e) := by
  intro i
  rw [realY,test_b hd,test_x hd]
  split <;> constructor <;> intro h
  · have : 25 = 2*i := by exact_mod_cast (show (25:ℝ) = 2*i by linarith)
    omega
  · have : 23 = 2*i := by exact_mod_cast (show (23:ℝ) = 2*i by linarith)
    omega
  · have : 23 = 2*i := by exact_mod_cast (show (23:ℝ) = 2*i by linarith)
    omega
  · have : 25 = 2*i := by exact_mod_cast (show (25:ℝ) = 2*i by linarith)
    omega

theorem test_x_injective {d : ℝ} (hd : d ≠ 0) (e : ℝ) :
    Function.Injective (realX d (test d e)) := by
  intro i j h
  rw [test_x hd, test_x hd] at h
  split_ifs at h
  · exact_mod_cast (show (i:ℝ) = j by linarith)
  · have : i+j = 24 := by exact_mod_cast (show (i:ℝ)+j = 24 by linarith)
    omega
  · have : i+j = 24 := by exact_mod_cast (show (i:ℝ)+j = 24 by linarith)
    omega
  · exact_mod_cast (show (i:ℝ) = j by linarith)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {a : ℝ}

def FirstM (a : ℝ) (F : ℝ → ℝ → Matrix ι ι ℝ) :=
  ∀ i j, First a (fun x t => F x t i j)

omit [DecidableEq ι] in
theorem FirstM.mul {F G : ℝ → ℝ → Matrix ι ι ℝ} (hf : FirstM a F) (hg : FirstM a G) :
    FirstM a (fun x t => F x t * G x t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact First.sum _ fun k => (hf i k).mul (hg k j)

theorem FirstM.pow {F : ℝ → ℝ → Matrix ι ι ℝ} (hf : FirstM a F) (n : ℕ) :
    FirstM a (fun x t => F x t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun i j => First.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

omit [DecidableEq ι] in
theorem FirstM.trace {F : ℝ → ℝ → Matrix ι ι ℝ} (hf : FirstM a F) :
    First a (fun x t => (F x t).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact First.sum _ (fun i => hf i i)

omit [Fintype ι] in
theorem first_pair (idx : ι → ℕ) {r s : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℕ → ℝ}
    (parity : ℕ) (hr : First a r) (hs : First a s)
    (hw : ∀ i, First a (fun x t => w x t i)) (hn : ∀ i, w a 0 i ≠ 0) :
    FirstM a (fun x t => realPair idx (r x t) (s x t) (w x t) parity) := by
  have hd (i) := ((hr.mul hr).sub (hs.mul hs)).mul ((hw i).inv (hn i))
  intro i j
  simp only [realPair, Matrix.of_apply]
  split_ifs
  · exact hd (idx i)
  · exact First.const _
  · exact (((First.const 2).mul ((hr.mul hr).add (hs.mul hs))).sub
      ((hw (idx j)).mul (hw (idx j)))).sub ((hd (idx j)).mul (hd (idx j)))
  · exact First.const _

variable {d : ℝ → ℝ} {p : ℝ → ℝ → P}

theorem first_XY (hd : RatF a d) (hd' : d a ≠ 0)
    (hp : ∀ i, First a (fun x t => p x t i)) (i : ℕ) :
    First a (fun x t => realX (d x) (p x t) i) ∧
    First a (fun x t => realY (d x) (p x t) i) := by
  have hb := ((((First.const 1).add (hp 0)).add (hp 1)).sub (hp 2)).mul
    (First.of_rat (hd.inv hd'))
  have hx : First a (fun x t => realX (d x) (p x t) i) := by
    simp only [realX]
    split
    · exact ((First.const 1).add (hp 0)).sub ((First.const i).mul hb)
    · exact (((First.const _).mul hb).sub (First.const 1)).sub (hp 0)
  exact ⟨hx, hb.sub hx⟩

omit [Fintype ι] in
theorem first_HG (idx : ι → ℕ) (hd : RatF a d) (hd' : d a ≠ 0)
    (hp : ∀ i, First a (fun x t => p x t i)) (hr : Regular (d a) (p a 0)) :
    FirstM a (fun x t => fieldH idx (d x) (p x t)) ∧
    FirstM a (fun x t => fieldG idx (d x) (p x t)) :=
  ⟨first_pair idx (w := fun x t => realX (d x) (p x t)) 1 (First.const _) (hp 0)
    (fun i => (first_XY hd hd' hp i).1) (fun i => (hr i).1),
   first_pair idx (w := fun x t => realY (d x) (p x t)) 0 (hp 1) (hp 2)
    (fun i => (first_XY hd hd' hp i).2) (fun i => (hr i).2)⟩

theorem first_K (idx : ι → ℕ) (hd : RatF a d) (hd' : d a ≠ 0)
    (hp : ∀ i, First a (fun x t => p x t i)) (hr : Regular (d a) (p a 0)) :
    FirstM a (fun x t => fieldK idx (d x) (p x t)) := by
  obtain ⟨hH,hG⟩ := first_HG idx hd hd' hp hr
  intro i j
  have h := (((hp 5).mul (hH i j)).add ((hp 6).mul (hG i j))).add
    ((hp 7).mul (((hH.mul hG) i j).add ((hG.mul hH) i j)))
  simp only [fieldK, Matrix.of_apply]
  by_cases he : i = j
  · simp only [if_pos he]
    have hx := (first_XY hd hd' hp (idx i)).1
    have ha := (((hp 3).mul hx).mul hx).add ((hp 4).mul hx)
    by_cases h9 : idx i = 9
    · simp only [if_pos h9]
      exact h.add ((ha.add (hp 8)).add (hp 9))
    · simp only [if_neg h9, add_zero]
      exact h.add (ha.add (hp 8))
  · simp only [if_neg he, add_zero]; exact h

theorem first_axis {q : ℝ → P} (hp : ∀ i, RatF a (fun x => q x i)) (l i : Site) :
    First a (fun x t => axis (q x) l t i) := by
  simp only [axis]
  split
  · exact (First.of_rat (hp i)).add First.param
  · exact (First.of_rat (hp i)).add (First.const _)

theorem first_axis_K (idx : ι → ℕ) {q : ℝ → P}
    (hd : RatF a d) (hd' : d a ≠ 0) (hp : ∀ i, RatF a (fun x => q x i))
    (hr : Regular (d a) (q a)) (l : Site) :
    FirstM a (fun x t => fieldK idx (d x) (axis (q x) l t)) :=
  first_K idx hd hd' (first_axis hp l) (by rw [axis_zero]; exact hr)

theorem rat_test {e : ℝ → ℝ} (hd : RatF a d) (he : RatF a e) (i : Site) :
    RatF a (fun x => test (d x) (e x) i) := by
  fin_cases i
  · exact RatF.const _
  · change RatF a (fun x => (d x - 16)/10)
    simp only [div_eq_mul_inv]; exact (hd.sub (RatF.const 16)).mul (RatF.const (10:ℝ)⁻¹)
  · change RatF a (fun x => (9-d x)/10)
    simp only [div_eq_mul_inv]; exact ((RatF.const 9).sub hd).mul (RatF.const _)
  · exact he
  · exact RatF.const _
  · exact (RatF.const _).mul he
  · exact (RatF.const _).mul he
  · exact he
  · exact RatF.const _
  · exact RatF.const _

theorem rat_testJac {e : ℝ → ℝ} (hd : RatF a d) (hd' : d a ≠ 0) (he : RatF a e) :
    RatF a (fun x => (testJac (d x) (e x)).det) :=
  RatF.det fun l j =>
    (((first_axis_K (Fin.val : Site → ℕ) hd hd' (rat_test hd he)
      (test_regular hd' _) l).pow (j.val+1)).trace).der

theorem eventual_window_rank :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ e : ℝ in cofinite, (testJac n e).det ≠ 0 := by
  have hd : ∀ᶠ d : ℝ in cofinite, (testJac d 1).det ≠ 0 :=
    (eventually_sup.mp ((rat_testJac (a := 11) RatF.id (by norm_num) (RatF.const 1)).nonzero
      real_jacobian_nonsingular)).2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (hd.filter_mono atTop_le_cofinite), eventually_gt_atTop 0] with n hn hpos
  exact (eventually_sup.mp ((rat_testJac (a := 1) (RatF.const n) (by positivity)
    RatF.id).nonzero hn)).2

end SynchronousBinary.Tsirelson.AppendixA
