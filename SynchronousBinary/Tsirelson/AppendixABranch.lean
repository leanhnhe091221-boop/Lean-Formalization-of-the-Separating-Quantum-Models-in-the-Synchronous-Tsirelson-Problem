import SynchronousBinary.Tsirelson.AppendixAAnalytic
import SynchronousBinary.Tsirelson.AppendixACaseI
import Mathlib.Analysis.Analytic.Polynomial

/-! Local analytic branches at a generic physical field. The germs of
the eigenvalues solve the same rational characteristic equation as at
the base point, with the original weights as the first three parameters. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology
variable {n : ℕ} {x : Fin 8 → ℝ}

theorem RationalAt.analytic {m : ℕ} {a : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ}
    (h : RationalAt a f) : AnalyticAt ℝ f a := by
  obtain ⟨p,q,hq,he⟩ := h.quotient
  have hp (P : MvPolynomial (Fin m) ℚ) : AnalyticAt ℝ (fun y => MvPolynomial.aeval y P) a :=
    AnalyticAt.aeval_mvPolynomial (f := id) (fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt a) P
  apply ((hp p).div (hp q) hq).congr
  filter_upwards [(hp q).continuousAt.eventually_ne hq] with y hy
  exact (he y hy).symm

theorem padded_rational (a : Fin 8 → ℝ) (i : Fin 10) :
    RationalAt a (fun y => pad8 y i) := by
  unfold pad8
  split
  · exact RationalAt.coord _
  · exact RationalAt.zero

theorem independent_regular (hn : (n:ℝ) ≠ 0) (hx : AlgebraicIndependent ℚ x) :
    Regular n (pad8 x) := by
  let a : Fin 8 → ℝ := fun i => if i = 1 then -1 else 0
  have hq := padded_rational a
  have hb : RationalAt a (fun z => realB n (pad8 z)) :=
    (((RationalAt.one.add (hq 0)).add (hq 1)).sub (hq 2)).mul ((RationalAt.nat _).inv hn)
  have hr : Regular n (pad8 a) := by
    have hba : realB n (pad8 a) = 0 := by
      change (1+0+(-1)-0:ℝ) * (n:ℝ)⁻¹ = 0
      ring
    have h₀ : pad8 a 0 = 0 := rfl
    intro i
    simp [realY,realX,hba,h₀]
    split <;> norm_num
  intro i
  have hX : RationalAt a (fun z => realX n (pad8 z) i) := by
    unfold realX
    split
    · exact (RationalAt.one.add (hq 0)).sub ((RationalAt.nat _).mul hb)
    · exact ((((RationalAt.nat _).add RationalAt.one).mul hb).sub RationalAt.one).sub (hq 0)
  exact ⟨fun h => (hr i).1 (hX.zero_near hx h).self_of_nhds,
    fun h => (hr i).2 ((hb.sub hX).zero_near hx h).self_of_nhds⟩

theorem analytic_field (hn : (n:ℝ) ≠ 0) (hx : AlgebraicIndependent ℚ x) (i j : Fin n) :
    AnalyticAt ℝ (fun y => fieldK Fin.val n (pad8 y) i j) x :=
  (RationalAt.field Fin.val (padded_rational x) hn (independent_regular hn hx) i j).analytic

theorem Matches.analytic_branches {q : Rigid.Weights n}
    (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hi : Function.Injective (eigen q x)) :
    ∃ r : (Fin 8 → ℝ) → Rigid.Site n → ℝ,
      r x = eigen q x ∧ AnalyticAt ℝ r x ∧
      ∀ᶠ y in 𝓝 x, ∀ i, (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 y)).charpoly.eval
        (r y i) = 0 :=
  analytic_roots (A := fun y => fieldK Fin.val (dim n) (pad8 y))
    (analytic_field (n := 2*n+1) (by positivity) hx) h.charpoly_eigen hi

end SynchronousBinary.Tsirelson.AppendixA
