import SynchronousBinary.Tsirelson.AppendixABlock

/-! Separation of the spectra of the window and the tail, obtained by
a polynomial determinant test at the diagonal specialization. -/
noncomputable section
set_option maxHeartbeats 750000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Polynomial Filter
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A B : ℝ → Matrix ι ι ℝ}

def RatM (A : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ i j, RatF 0 (fun x => A x i j)

omit [Fintype ι] [DecidableEq ι] in
theorem RatM.const (M : Matrix ι ι ℝ) : RatM (fun _ => M) :=
  fun _ _ => RatF.const _

omit [Fintype ι] [DecidableEq ι] in
theorem RatM.add (h : RatM A) (g : RatM B) : RatM (fun x => A x+B x) :=
  fun i j => (h i j).add (g i j)

omit [Fintype ι] [DecidableEq ι] in
theorem RatM.sub (h : RatM A) (g : RatM B) : RatM (fun x => A x-B x) :=
  fun i j => (h i j).sub (g i j)

omit [DecidableEq ι] in
theorem RatM.mul (h : RatM A) (g : RatM B) : RatM (fun x => A x*B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact RatF.sum _ (fun k => (h i k).mul (g k j))

theorem RatM.aeval_const (h : RatM A) (p : ℝ[X]) : RatM (fun x => aeval (A x) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact RatM.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc]
    simp only [map_mul,aeval_X] at ih ⊢
    exact ih.mul h

theorem RatM.aeval_C {f : ℝ → ℝ} (hf : RatF 0 f) :
    RatM (fun x => aeval (A x) (C (f x))) := by
  intro i j
  simp only [Polynomial.aeval_C, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self_apply]
  split
  · exact hf
  · exact RatF.const _

theorem RatM.aeval_sum {α : Type} {P : ℝ → α → ℝ[X]} (s : Finset α)
    (h : ∀ i, RatM (fun x => aeval (A x) (P x i))) :
    RatM (fun x => aeval (A x) (∑ i ∈ s, P x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,map_zero]; exact RatM.const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi,map_add]; exact (h i).add ih

theorem RatM.aeval_prod {α : Type} {P : ℝ → α → ℝ[X]} (s : Finset α)
    (h : ∀ i, RatM (fun x => aeval (A x) (P x i))) :
    RatM (fun x => aeval (A x) (∏ i ∈ s, P x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,map_one]; exact RatM.const _
  | @insert i s hi ih => simp only [Finset.prod_insert hi,map_mul]; exact (h i).mul ih

theorem RatM.aeval_charpoly {T : ℝ → Matrix κ κ ℝ} (h : RatM A) (g : RatM T) :
    RatM (fun x => aeval (A x) (T x).charpoly) := by
  simp only [Matrix.charpoly, Matrix.det_apply']
  refine RatM.aeval_sum _ ?_
  intro σ
  simp only [map_mul]
  refine (h.aeval_const _).mul (RatM.aeval_prod _ ?_)
  intro i
  simp only [Matrix.charmatrix_apply, map_sub]
  exact (h.aeval_const _).sub (RatM.aeval_C (g (σ i) i))

theorem sep_diag {a : ι → ℝ} {b : κ → ℝ} (h : ∀ i j, a i ≠ b j) :
    IsUnit (aeval (diagonal a) (diagonal b).charpoly) := by
  rw [charpoly_diagonal]
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,map_mul]
    apply IsUnit.mul _ ih
    rw [map_sub,aeval_X,aeval_C,Matrix.algebraMap_eq_diagonal,diagonal_sub,
      Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal,isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => sub_ne_zero.mpr (h i j)

theorem eventual_separation {T : ℝ → Matrix κ κ ℝ} (h : RatM A) (g : RatM T)
    {a : ι → ℝ} {b : κ → ℝ} (ha : A 0 = diagonal a) (hb : T 0 = diagonal b)
    (hab : ∀ i j, a i ≠ b j) :
    ∀ᶠ e in cofinite, IsUnit (aeval (A e) (T e).charpoly) := by
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have he : IsUnit (aeval (A 0) (T 0).charpoly) := by rw [ha,hb]; exact sep_diag hab
  exact (eventually_sup.mp ((RatF.det (h.aeval_charpoly g)).nonzero
    ((Matrix.isUnit_iff_isUnit_det _).mp he).ne_zero)).2

theorem rat_field {d : ℝ} (hd : d ≠ 0) (idx : ι → ℕ) :
    RatM (fun e => fieldK idx d (test d e)) := by
  have h := first_K idx (a := 0) (p := fun x _ => test d x) (RatF.const d) hd
    (fun i => First.of_rat (rat_test (RatF.const d) RatF.id i)) (test_regular hd _)
  exact fun i j => (h i j).val

theorem zero_field (d : ℝ) (idx : ι → ℕ) :
    fieldK idx d (test d 0) = diagonal (fun i => 2 * realX d (test d 0) (idx i)) := by
  ext i j
  simp [fieldK,test,Matrix.diagonal_apply]

end SynchronousBinary.Tsirelson.AppendixA
