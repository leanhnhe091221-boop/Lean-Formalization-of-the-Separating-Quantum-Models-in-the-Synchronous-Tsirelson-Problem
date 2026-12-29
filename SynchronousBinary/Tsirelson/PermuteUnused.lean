import SynchronousBinary.Tsirelson.PermutePhysical
import SynchronousBinary.Tsirelson.PermuteRelation
import SynchronousBinary.Tsirelson.GapIndependentRatio

/-! The denominator bound in Appendix A.2 for the actual physical
spectrum. No assumption about the choice of the base root is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Permute MvPolynomial

variable {n : ℕ} {q : Rigid.Weights n} {x : Fin 8 → ℝ}

theorem Matches.unused_degree (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hn : 40 ≤ n) (f : Option (Fin 8) → Rigid.Site n) (hf : Function.Injective f)
    (A B : MvPolynomial (Fin 8) ℚ) (hb : B ≠ 0)
    (hr : SumRel (eigen q x) f A B) : 2 ≤ B.totalDegree := by
  have hc : 81 ≤ Fintype.card (Rigid.Site n) := by
    simp only [Rigid.Site,Fintype.card_fin]
    omega
  exact (h.eigen_full hx).unused_degree hc (eigen_scale q x h hx) hf hb hr

end SynchronousBinary.Tsirelson.AppendixA
