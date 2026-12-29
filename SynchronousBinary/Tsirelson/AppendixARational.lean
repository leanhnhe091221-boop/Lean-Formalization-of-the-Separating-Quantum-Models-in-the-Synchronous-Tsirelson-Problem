import SynchronousBinary.Tsirelson.AppendixAField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! Rational dependence along one real parameter. A rational expression must
be regular at its designated specialization and at all but finitely many
other points. This is enough for transferring a nonzero specialization both
to arbitrary large integer dimensions and to perturbations of size tending to zero. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Polynomial

def regularFilter (a : ℝ) : Filter ℝ := pure a ⊔ cofinite

def RatF (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℝ, ∀ᶠ x in regularFilter a,
    q.eval x ≠ 0 ∧ f x = p.eval x / q.eval x

variable {a : ℝ} {f g : ℝ → ℝ}

theorem at_point {P : ℝ → Prop} (h : ∀ᶠ x in regularFilter a, P x) : P a :=
  eventually_pure.mp (eventually_sup.mp h).1

theorem RatF.const (c : ℝ) : RatF a (fun _ => c) :=
  ⟨C c, 1, Eventually.of_forall fun x => by simp⟩

theorem RatF.id : RatF a (fun x => x) :=
  ⟨X, 1, Eventually.of_forall fun x => by simp⟩

theorem RatF.congr (hf : RatF a f) (he : f =ᶠ[regularFilter a] g) : RatF a g := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨p,q,?_⟩
  filter_upwards [h,he] with x hx he
  exact ⟨hx.1, he.symm.trans hx.2⟩

theorem RatF.nonzero (hf : RatF a f) (ha : f a ≠ 0) :
    ∀ᶠ x in regularFilter a, f x ≠ 0 := by
  obtain ⟨p,q,h⟩ := hf
  have hp : p.eval a ≠ 0 := by
    intro hz
    apply ha
    rw [(at_point h).2,hz,zero_div]
  have hp' : p ≠ 0 := fun h0 => hp (by simp [h0])
  have hp'' : ∀ᶠ x in regularFilter a, p.eval x ≠ 0 := by
    refine eventually_sup.mpr ⟨eventually_pure.mpr hp,?_⟩
    exact (finite_setOfPred_isRoot hp').eventually_cofinite_notMem
  filter_upwards [h,hp''] with x hx hpx
  rw [hx.2]
  exact div_ne_zero hpx hx.1

theorem RatF.add (hf : RatF a f) (hg : RatF a g) : RatF a (fun x => f x + g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s+q*r,q*s,?_⟩
  filter_upwards [h,k] with x hx hy
  simp only [Polynomial.eval_add, Polynomial.eval_mul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, div_add_div _ _ hx.1 hy.1⟩

theorem RatF.mul (hf : RatF a f) (hg : RatF a g) : RatF a (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*r,q*s,?_⟩
  filter_upwards [h,k] with x hx hy
  simp only [Polynomial.eval_mul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, div_mul_div_comm ..⟩

theorem RatF.neg (hf : RatF a f) : RatF a (fun x => -f x) := by
  simpa only [neg_one_mul] using (RatF.const (-1)).mul hf

theorem RatF.sub (hf : RatF a f) (hg : RatF a g) : RatF a (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem RatF.inv (hf : RatF a f) (ha : f a ≠ 0) : RatF a (fun x => (f x)⁻¹) := by
  have hn := hf.nonzero ha
  obtain ⟨p,q,h⟩ := hf
  refine ⟨q,p,?_⟩
  filter_upwards [h,hn] with x hx hnx
  refine ⟨fun hz => hnx (by rw [hx.2,hz,zero_div]),?_⟩
  rw [hx.2, inv_div]

theorem RatF.sum {ι : Type} (s : Finset ι) {F : ℝ → ι → ℝ}
    (h : ∀ i, RatF a (fun x => F x i)) : RatF a (fun x => ∑ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RatF.const (a := a) 0)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem RatF.prod {ι : Type} (s : Finset ι) {F : ℝ → ι → ℝ}
    (h : ∀ i, RatF a (fun x => F x i)) : RatF a (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RatF.const (a := a) 1)
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem RatF.det {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, RatF a (fun x => M x i j)) : RatF a (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  exact RatF.sum _ fun σ => (RatF.const _).mul (RatF.prod _ fun i => h (σ i) i)

structure First (a : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  val : RatF a (fun x => F x 0)
  der : RatF a (fun x => deriv (F x) 0)
  diff : ∀ᶠ x in regularFilter a, DifferentiableAt ℝ (F x) 0

namespace First
variable {F G : ℝ → ℝ → ℝ}

theorem of_rat (h : RatF a f) : First a (fun x _ => f x) := by
  refine ⟨h,?_,Eventually.of_forall fun x => differentiableAt_const _⟩
  simp only [deriv_const']
  exact RatF.const _

theorem const (c : ℝ) : First a (fun _ _ => c) := of_rat (RatF.const _)

theorem param : First a (fun _ t => t) := by
  refine ⟨RatF.const _,?_,Eventually.of_forall fun _ => differentiableAt_id⟩
  simpa using (RatF.const (a := a) 1)

theorem add (h : First a F) (k : First a G) : First a (fun x t => F x t + G x t) := by
  refine ⟨h.val.add k.val, (h.der.add k.der).congr ?_, ?_⟩
  · filter_upwards [h.diff,k.diff] with x hx kx
    exact (deriv_fun_add hx kx).symm
  · filter_upwards [h.diff,k.diff] with x hx kx using hx.add kx

theorem sub (h : First a F) (k : First a G) : First a (fun x t => F x t - G x t) := by
  refine ⟨h.val.sub k.val, (h.der.sub k.der).congr ?_, ?_⟩
  · filter_upwards [h.diff,k.diff] with x hx kx
    exact (deriv_fun_sub hx kx).symm
  · filter_upwards [h.diff,k.diff] with x hx kx using hx.sub kx

theorem mul (h : First a F) (k : First a G) : First a (fun x t => F x t * G x t) := by
  refine ⟨h.val.mul k.val, ((h.der.mul k.val).add (h.val.mul k.der)).congr ?_, ?_⟩
  · filter_upwards [h.diff,k.diff] with x hx kx
    exact (deriv_fun_mul hx kx).symm
  · filter_upwards [h.diff,k.diff] with x hx kx using hx.mul kx

theorem inv (h : First a F) (he : F a 0 ≠ 0) : First a (fun x t => (F x t)⁻¹) := by
  have hn := h.val.nonzero he
  refine ⟨h.val.inv he, (h.der.neg.mul ((h.val.mul h.val).inv (mul_ne_zero he he))).congr ?_, ?_⟩
  · filter_upwards [h.diff,hn] with x hx nx
    simpa only [div_eq_mul_inv, sq] using! (hx.hasDerivAt.inv nx).deriv.symm
  · filter_upwards [h.diff,hn] with x hx nx using hx.inv nx

theorem sum {ι : Type} (s : Finset ι) {H : ℝ → ℝ → ι → ℝ}
    (h : ∀ i, First a (fun x t => H x t i)) :
    First a (fun x t => ∑ i ∈ s, H x t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (First.const (a := a) 0)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end First
end SynchronousBinary.Tsirelson.AppendixA
