import SynchronousBinary.Tsirelson.GapIndependentJet
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! A direction killing an independent family of algebraic functions
also kills each original coordinate. Separability is used only in the
Bézout identity for a minimal polynomial and its derivative. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.Branch
open Filter Polynomial
set_option maxHeartbeats 800000

namespace Jet

variable {K : IntermediateField ℚ G} {z : G} {a b : ℝ}

theorem polynomial (h : Jet z a b) (hk : ∀ v : K, ∃ c, Jet (v : G) c 0)
    (p : K[X]) :
    ∃ c d e, Jet (aeval z p) c (d*b) ∧ Jet (aeval z p.derivative) d e := by
  induction p using Polynomial.induction_on with
  | C v =>
    obtain ⟨c,hc⟩ := hk v
    refine ⟨c,0,0,?_,?_⟩
    · rw [aeval_C,zero_mul]; exact hc
    · rw [derivative_C,map_zero]; exact zero
  | add p q hp hq =>
    obtain ⟨c,d,e,hp,hp'⟩ := hp
    obtain ⟨f,g,i,hq,hq'⟩ := hq
    refine ⟨c+f,d+g,e+i,?_,?_⟩
    · rw [map_add,add_mul]; exact hp.add hq
    · rw [derivative_add,map_add]; exact hp'.add hq'
  | monomial n r hn =>
    obtain ⟨c,d,e,hp,hp'⟩ := hn
    rw [pow_succ,← mul_assoc]
    refine ⟨c*a,d*a+c,e*a+d*b+d*b,?_,?_⟩
    · rw [map_mul,aeval_X,show (d*a+c)*b = d*b*a+c*b by ring]
      exact hp.mul h
    · rw [derivative_mul,derivative_X,mul_one,map_add,map_mul,aeval_X]
      exact (hp'.mul h).add hp

theorem flat_of_algebraic (h : Jet z a b) (hk : ∀ v : K, ∃ c, Jet (v : G) c 0)
    (hz : IsAlgebraic K z) : b = 0 := by
  let p : K[X] := minpoly K z
  have hp : aeval z p = 0 := minpoly.aeval K z
  have hs : p.Separable := (minpoly.irreducible hz.isIntegral).separable
  obtain ⟨s,t,hst⟩ := (separable_def' p).mp hs
  have hi := congrArg (aeval z) hst
  rw [map_add,map_mul,hp,mul_zero,zero_add,map_mul,map_one] at hi
  obtain ⟨c,d,e,hv,hd⟩ := h.polynomial hk p
  obtain ⟨u,v,w,ht,_⟩ := h.polynomial hk t
  have hone := ht.mul hd
  rw [hi] at hone
  have hd0 : d ≠ 0 := right_ne_zero_of_mul ((hone.unique one).1.trans_ne one_ne_zero)
  rw [hp] at hv
  exact (mul_eq_zero.mp (hv.unique zero).2).resolve_left hd0

end Jet

open AlgebraicIndependent
variable {m : ℕ}

theorem reverse_algebraic {x y : Fin m → G} (hi : AlgebraicIndependent ℚ y)
    (hy : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) (i : Fin m) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) (x i) := by
  let M := matroid ℚ G
  have hcl : Set.range y ⊆ M.closure (Set.range x) := by
    rw [show M = matroid ℚ G from rfl,matroid_closure_eq]
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hy j)
  have hin : M.Indep (Set.range y) := (algebraicIndependent_subtype_range hi.injective).mpr hi
  have hs : insert (x i) (Set.range y) ⊆ M.closure (Set.range x) :=
    Set.insert_subset (M.mem_closure_of_mem' (Set.mem_range_self i)) hcl
  have hm : x i ∈ M.closure (Set.range y) := by
    by_contra hn
    have h := (M.eRk_mono hs).trans ((M.eRk_closure_eq _).trans_le (M.eRk_le_encard _))
    rw [Matroid.eRk_insert_eq_add_one (show x i ∈ M.E \ M.closure (Set.range y) from
      ⟨Set.mem_univ _,hn⟩),hin.eRk_eq_encard,← Set.image_univ (f := y),
      hi.injective.encard_image,Set.encard_univ,← Set.image_univ (f := x)] at h
    have h' := h.trans (Set.encard_image_le _ _)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h'
    rw [← Nat.cast_one (R := ENat),← Nat.cast_add,Nat.cast_le] at h'
    exact (Nat.not_succ_le_self _) h'
  rw [show M = matroid ℚ G from rfl,matroid_closure_eq] at hm
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr hm

end SynchronousBinary.Tsirelson.AppendixA.Branch
