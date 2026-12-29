import SynchronousBinary.Tsirelson.Unbalanced
import SynchronousBinary.Tsirelson.Definitions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.Real.Irrational

/-! Section 3.4. A polynomial curve sees a semialgebraic set as either
full or empty sufficiently close to the origin from the right. The proof
uses finite polynomial root sets and connectedness, avoiding quantifier
elimination. This suffices for both the extreme marginals and D(4). -/
noncomputable section
namespace SynchronousBinary.Tsirelson

open Polynomial Set

/-- Finite Boolean combinations of strict real polynomial inequalities
in the specified coordinates. Non-strict inequalities and equality are
obtained by taking complements and finite Boolean combinations. -/
inductive SemialgebraicIn {V ι : Type*} (coord : V → ι → ℝ) : Set V → Prop
  | positive (p : MvPolynomial ι ℝ) :
      SemialgebraicIn coord {v | 0 < MvPolynomial.eval (coord v) p}
  | compl {s : Set V} : SemialgebraicIn coord s → SemialgebraicIn coord sᶜ
  | union {s t : Set V} : SemialgebraicIn coord s → SemialgebraicIn coord t →
      SemialgebraicIn coord (s ∪ t)

lemma polynomial_sign_stable (p : Polynomial ℝ) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Ioo 0 ε, ∀ y ∈ Ioo 0 ε, 0 < p.eval x ↔ 0 < p.eval y := by
  by_cases hz : p = 0
  · exact ⟨1,by norm_num,fun x _ y _ => by simp [hz]⟩
  let R := {x | p.IsRoot x} \ ({0} : Set ℝ)
  have hR : R.Finite := (Polynomial.finite_setOfPred_isRoot hz).sdiff
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hR.isClosed.isOpen_compl 0 (by simp [R])
  have hn (x : ℝ) (hx : x ∈ Ioo 0 ε) : p.eval x ≠ 0 := by
    have hb : x ∈ Metric.ball 0 ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2
    exact fun hx' => (he hb) ⟨hx',hx.1.ne'⟩
  have step (x : ℝ) (hx : x ∈ Ioo 0 ε) (y : ℝ) (hy : y ∈ Ioo 0 ε)
      (h : 0 < p.eval x) : 0 < p.eval y := by
    by_contra! h'
    obtain ⟨z,hz',he'⟩ := isPreconnected_Ioo.intermediate_value hy hx
      p.continuous.continuousOn (show 0 ∈ Icc (p.eval y) (p.eval x) from ⟨h',h.le⟩)
    exact hn z hz' he'
  exact ⟨ε,hε,fun x hx y hy => ⟨step x hx y hy,step y hy x hx⟩⟩

theorem SemialgebraicIn.curve_stable {V ι : Type*} {coord : V → ι → ℝ} {s : Set V}
    (hs : SemialgebraicIn coord s) (γ : ℝ → V) (q : ι → Polynomial ℝ)
    (hγ : ∀ t i, coord (γ t) i = (q i).eval t) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Ioo 0 ε, ∀ y ∈ Ioo 0 ε, γ x ∈ s ↔ γ y ∈ s := by
  induction hs with
  | positive p =>
    let P := p.eval₂ Polynomial.C q
    have he (t : ℝ) : P.eval t = MvPolynomial.eval (coord (γ t)) p := by
      change (evalRingHom t) (p.eval₂ Polynomial.C q) = _
      have hc : (evalRingHom t).comp (Polynomial.C : ℝ →+* Polynomial ℝ) = RingHom.id _ := by
        ext a
        simp
      rw [MvPolynomial.hom_eval₂, hc, MvPolynomial.eval₂_id]
      congr 1
      exact congrArg MvPolynomial.eval (_root_.funext fun i => (hγ t i).symm)
    simpa only [Set.mem_ofPred_eq, he] using polynomial_sign_stable P
  | compl _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    exact ⟨ε,hε,fun x hx y hy => not_congr (h x hx y hy)⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨ε,hε,h⟩ := ih₁
    obtain ⟨δ,hδ,g⟩ := ih₂
    refine ⟨min ε δ, lt_min hε hδ, fun x hx y hy => ?_⟩
    exact or_congr (h x ⟨hx.1, (lt_min_iff.mp hx.2).1⟩ y ⟨hy.1, (lt_min_iff.mp hy.2).1⟩)
      (g x ⟨hx.1, (lt_min_iff.mp hx.2).2⟩ y ⟨hy.1, (lt_min_iff.mp hy.2).2⟩)

theorem not_semialgebraic_of_curve {V ι : Type*} (coord : V → ι → ℝ) (s : Set V)
    (γ : ℝ → V) (q : ι → Polynomial ℝ) (hγ : ∀ t i, coord (γ t) i = (q i).eval t)
    (hr : ∀ ε > (0 : ℝ), ∃ t ∈ Ioo 0 ε, γ t ∈ s)
    (hi : ∀ t : ℝ, 0 < t → Irrational t → γ t ∉ s) : ¬ SemialgebraicIn coord s := by
  intro hs
  obtain ⟨ε,hε,h⟩ := hs.curve_stable γ q hγ
  obtain ⟨t,ht,ht'⟩ := hr ε hε
  obtain ⟨u,hu,hu'⟩ := exists_irrational_btwn hε
  exact hi u hu'.1 hu ((h t ht u hu').mp ht')

def extremeMarginals : Set (Fin 4 → ℝ) :=
  (fun M : Moments (Fin 4) => fun i => M i i) '' (D 4).extremePoints ℝ

/-- The nonsemialgebraicity of the marginal locus, assuming only the
classification of noncentral diagonals in Theorem 1.3(i). -/
theorem extreme_marginals_not_semialgebraic
    (hpat : ∀ t : Fin 4 → ℝ, (∃ i, t i ≠ 1/2) →
      (t ∈ extremeMarginals ↔ ∃ d : ℕ, 0 < d ∧ MarginalPattern t d)) :
    ¬ SemialgebraicIn id extremeMarginals := by
  let γ (t : ℝ) (i : Fin 4) := if i = 0 then 1/2 + t else 1/2
  let q (i : Fin 4) : Polynomial ℝ := if i = 0 then C (1/2) + X else C (1/2)
  have hγ (t : ℝ) (i : Fin 4) : id (γ t) i = (q i).eval t := by
    by_cases h : i = 0 <;> simp [γ,q,h]
  have hn (t : ℝ) (ht : 0 < t) : ∃ i, γ t i ≠ 1/2 := by
    refine ⟨0,?_⟩
    simp [γ, ht.ne']
  refine not_semialgebraic_of_curve id _ γ q hγ ?_ ?_
  · intro ε hε
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hε
    let d := 2 * (n+1)
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hp : 0 < d := by omega
    have ht : 0 < 1/(d : ℝ) := by positivity
    refine ⟨1/(d : ℝ), ⟨ht,?_⟩, (hpat _ (hn _ ht)).mpr ⟨d,hp,Or.inr ?_⟩⟩
    · apply lt_of_le_of_lt _ hn'
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show n+1 ≤ d by dsimp [d]; omega)
    · exact ⟨⟨n+1,by dsimp [d]; omega⟩,hd,0,Or.inl (by simp [γ]),fun i hi => by simp [γ,hi]⟩
  · intro t ht hi hm
    obtain ⟨d,hd,h⟩ := (hpat _ (hn t ht)).mp hm
    have hir : Irrational (γ t 0) := by
      simpa [γ] using hi.ratCast_add (1/2)
    apply hir
    rcases h with ⟨_,ho⟩ | ⟨_,_,j,hj,hj'⟩
    · rcases ho 0 with he | he
      · exact ⟨1/2 + 1/(2*(d:ℚ)),by push_cast; exact he.symm⟩
      · exact ⟨1/2 - 1/(2*(d:ℚ)),by push_cast; exact he.symm⟩
    · by_cases hj₀ : (0 : Fin 4) = j
      · subst j
        rcases hj with he | he
        · exact ⟨1/2 + 1/(d:ℚ),by push_cast; exact he.symm⟩
        · exact ⟨1/2 - 1/(d:ℚ),by push_cast; exact he.symm⟩
      · exact ⟨1/2,by push_cast; exact (hj' 0 hj₀).symm⟩

end SynchronousBinary.Tsirelson
