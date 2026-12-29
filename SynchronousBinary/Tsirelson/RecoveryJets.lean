import SynchronousBinary.Tsirelson.Recovery
import Mathlib.LinearAlgebra.Lagrange

/-! Interpolation and cancellation at fixed spacing in Proposition 6.1.
We use a polynomial p for the derivative f' in (6.3). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter Topology Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Hermite interpolation via squared Lagrange polynomials. -/
theorem interpolate_jets (a z h : I → ℝ) (ha : Function.Injective a) :
    ∃ p : ℝ[X], (∀ i, p.eval (a i) = z i) ∧
      (∀ i, (derivative p).eval (a i) = h i) := by
  let b := Lagrange.basis Finset.univ a
  let c i := h i - 2 * z i * (derivative (b i)).eval (a i)
  let P i := b i * b i * (C (z i) + C (c i) * (X - C (a i)))
  have hself (i) : (b i).eval (a i) = 1 :=
    Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i)
  have hne (i j) (e : i ≠ j) : (b i).eval (a j) = 0 :=
    Lagrange.eval_basis_of_ne e (Finset.mem_univ j)
  refine ⟨∑ i, P i,fun j => ?_,fun j => ?_⟩
  · rw [eval_finsetSum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [P,hself]
    · intro i _ hij; simp [P,hne i j hij]
  · rw [map_sum,eval_finsetSum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [P,derivative_mul,hself,c]
      <;> ring
    · intro i _ hij
      simp [P,derivative_mul,hne i j hij]

/-- Divided difference of the derivative polynomial, with the diagonal
filled by its derivative. -/
def divided (a : I → ℝ) (p : ℝ[X]) (u v : I) : ℝ :=
  if u = v then (derivative p).eval (a u)
  else (p.eval (a u) - p.eval (a v)) / (a u - a v)

def jetTest (a : I → ℝ) (p : ℝ[X]) (z : I → ℝ) (L : Moments I) : ℝ :=
  (∑ u, p.eval (a u) * z u) + ∑ u, ∑ v, divided a p u v * L u v

/-- A comparison of each primitive monomial, divided by t²/2.
The nuisance sequence z need not even be bounded. -/
def PowerTests (a : I → ℝ) (z : ℕ → I → ℝ) (L : ℕ → Moments I) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => jetTest a (X ^ k) (z n) (L n)) atTop (𝓝 0)

theorem polynomial_tests (a : I → ℝ) (z : ℕ → I → ℝ) (L : ℕ → Moments I)
    (H : PowerTests a z L) (p : ℝ[X]) :
    Tendsto (fun n => jetTest a p (z n) (L n)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hd (u v) : divided a (p + q) u v = divided a p u v + divided a q u v := by
      by_cases e : u = v <;> simp [divided,e] <;> ring
    simp only [jetTest,hd,eval_add,add_mul,Finset.sum_add_distrib]
    ring
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    have h := (H k).const_mul c
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hd (u v) : divided a (C c * X^k) u v = c * divided a (X^k) u v := by
      by_cases e : u = v <;> simp [divided,e,derivative_C_mul] <;> ring
    simp only [jetTest,hd,eval_mul,eval_C,mul_assoc,← Finset.mul_sum,mul_add]

/-- Cancel the two unknown first variations at each n, before taking limits. -/
theorem cancel_first (a b : I → ℝ) (z : ℕ → I → ℝ) (L : ℕ → Moments I)
    (F : Moments I) (hL : Tendsto L atTop (𝓝 F))
    (ha : PowerTests a z L) (hb : PowerTests b (-z) L) (p q : ℝ[X])
    (he : ∀ u, p.eval (a u) = q.eval (b u)) :
    ∑ u, ∑ v, (divided a p u v + divided b q u v) * F u v = 0 := by
  have hp := (polynomial_tests a z L ha p).add (polynomial_tests b (-z) L hb q)
  rw [add_zero] at hp
  have hc : Tendsto (fun n => ∑ u, ∑ v, (divided a p u v + divided b q u v) * L n u v)
      atTop (𝓝 0) := by
    refine hp.congr' (Eventually.of_forall fun n => ?_)
    simp only [jetTest,he,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
      add_mul,Finset.sum_add_distrib]
    ring
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL u) v).const_mul
      (divided a p u v + divided b q u v)) hc

private theorem isolate (a b : I → ℝ) (z : ℕ → I → ℝ) (L : ℕ → Moments I)
    (F : Moments I) (hL : Tendsto L atTop (𝓝 F))
    (ha : PowerTests a z L) (hb : PowerTests b (-z) L)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (hs : ∀ u v, F u v = F v u) (x h : I → ℝ) :
    (∑ u, h u * F u u) + 2 * (∑ u, x u *
      ∑ v, ((a u - a v)⁻¹ + (b u - b v)⁻¹) * F u v) = 0 := by
  obtain ⟨p,hp,hp'⟩ := interpolate_jets a x h ia
  obtain ⟨q,hq,hq'⟩ := interpolate_jets b x 0 ib
  have he := cancel_first a b z L F hL ha hb p q (fun i => (hp i).trans (hq i).symm)
  let D (u v : I) := ((a u - a v)⁻¹ + (b u - b v)⁻¹) * F u v
  have hd (u v) : D v u = -D u v := by
    unfold D
    rw [hs v u, ← neg_sub (a u), ← neg_sub (b u),inv_neg,inv_neg]
    ring
  have hf (u v : I) : (divided a p u v + divided b q u v) * F u v =
      (if u = v then h u * F u u else 0) + (x u * D u v + x v * D v u) := by
    rw [hd u v]
    by_cases e : u = v
    · subst v; simp [divided,hp',hq',D]
    · simp only [divided,if_neg e,hp,hq,D,div_eq_mul_inv]
      ring
  simp only [hf,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at he
  have hs' : (∑ u, ∑ v, x v * D v u) = ∑ u, ∑ v, x u * D u v := Finset.sum_comm
  rw [hs', ← two_mul] at he
  simpa only [D,Finset.mul_sum] using he

variable {m : ℕ}

/-- Extract both equations in (6.4) from the power tests for the two grids. -/
theorem extract_rows {δ : ℝ} (hp : 0 < δ) (hle : δ ≤ 1)
    (z : ℕ → Index m → ℝ) (L : ℕ → Moments (Index m))
    (F : Moments (Index m)) (hL : Tendsto L atTop (𝓝 F))
    (ha : PowerTests (location 1) z L) (hb : PowerTests (location δ) (-z) L)
    (hs : ∀ u v, F u v = F v u) : (∀ u, F u u = 0) ∧ Rows δ F := by
  have hi {d : ℝ} (hd : 0 < d) (hl : d ≤ 1) :
      Function.Injective (location (m := m) d) := by
    intro u v he
    by_contra hne
    exact gap_ne hd hl u v hne (by rw [gap_eq,he,sub_self])
  have H := isolate _ _ z L F hL ha hb (hi zero_lt_one le_rfl) (hi hp hle) hs
  constructor
  · intro i
    simpa [ite_mul] using H 0 (fun u => if i = u then 1 else 0)
  · intro i
    have h := H (fun u => if i = u then 1 else 0) 0
    simpa [ite_mul,gap_eq] using h

end SynchronousBinary.Tsirelson.Recovery
