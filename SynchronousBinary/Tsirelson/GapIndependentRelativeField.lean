import SynchronousBinary.Tsirelson.GapIndependentRelativeRank
import SynchronousBinary.Tsirelson.GapIndependentNormalize
import SynchronousBinary.Tsirelson.AppendixAChart

/-! Algebraicity of the remaining coordinates on an inverse chart.
Both the input parameters and the normalized parameters are recovered
up to algebraic extension, by comparing tuples of lengths eight and seven. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Word Matrix
set_option maxHeartbeats 650000

theorem algebraic_ratio {K : IntermediateField ℚ ℝ} {x y a : ℝ}
    (ha : a ≠ 0) (hx : IsAlgebraic K (x / a)) (hy : IsAlgebraic K (y / a)) :
    IsAlgebraic K (x / y) := by
  have h := (algebraicClosure K ℝ).div_mem (mem_algebraicClosure_iff.mpr hx)
    (mem_algebraicClosure_iff.mpr hy)
  rw [div_div_div_cancel_right₀ ha] at h
  exact mem_algebraicClosure_iff.mp h

theorem relative_of_normalized {x z : GapVector} (hx : x 3 ≠ 0) (hz : AlgebraicIndependent ℚ z)
    (ha : ∀ i, IsAlgebraic (normalizedField x) (z i / x 3))
    {u : ℝ} (hu : IsAlgebraic (normalizedField x) (u / x 3)) :
    IsAlgebraic (relativeField z) (u / z 7) := by
  have h := independent_change (x := normalized x) (relative_independent hz)
    (fun i => algebraic_ratio hx (ha 7) (ha i.castSucc))
  rw [relativeField_eq z (hz.ne_zero 7)]
  exact h.2 _ (algebraic_ratio hx hu (ha 7))

abbrev parameterField (x : GapVector) := IntermediateField.adjoin ℚ (Set.range x)

theorem field_entry_mem {n : ℕ} (x : GapVector) (i j : Rigid.Site n) :
    fieldK Fin.val (dim n) (pad8 x) i j ∈ parameterField x := by
  let K := parameterField x
  let p := pad8 x
  have h (l : Fin 8) : x l ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)
  have h0 : p 0 ∈ K := h 0
  have h1 : p 1 ∈ K := h 1
  have h2 : p 2 ∈ K := h 2
  have hb : realB (dim n) p ∈ K := K.mul_mem (K.sub_mem (K.add_mem
    (K.add_mem K.one_mem h0) h1) h2) (K.inv_mem (K.natCast_mem (2*n+1)))
  have hx (l) : realX (dim n) p l ∈ K := by
    unfold realX
    split
    · exact K.sub_mem (K.add_mem K.one_mem h0) (K.mul_mem (K.natCast_mem l) hb)
    · exact K.sub_mem (K.sub_mem (K.mul_mem (K.add_mem (K.natCast_mem l) K.one_mem)
        hb) K.one_mem) h0
  have hy (l) : realY (dim n) p l ∈ K := K.sub_mem hb (hx l)
  let idx := (Fin.val : Rigid.Site n → ℕ)
  have hh (l r) : fieldH idx (dim n) p l r ∈ K := pair_mem K idx K.one_mem h0 hx 1 l r
  have hg (l r) : fieldG idx (dim n) p l r ∈ K := pair_mem K idx h1 h2 hy 0 l r
  have hm {A B : Matrix (Rigid.Site n) (Rigid.Site n) ℝ}
      (ha : ∀ i j, A i j ∈ K) (hb : ∀ i j, B i j ∈ K) : (A*B) i j ∈ K := by
    rw [Matrix.mul_apply]
    exact K.sum_mem fun l _ => K.mul_mem (ha i l) (hb l j)
  simp only [fieldK,Matrix.of_apply]
  refine K.add_mem (K.add_mem (K.add_mem (K.mul_mem (h 5) (hh i j)) (K.mul_mem (h 6) (hg i j)))
    (K.mul_mem (h 7) (K.add_mem (hm hh hg) (hm hg hh)))) ?_
  have h8 : pad8 x 8 = 0 := rfl
  have h9 : pad8 x 9 = 0 := rfl
  split
  · simp only [h8,h9,ite_self,add_zero]
    exact K.add_mem (K.mul_mem (K.mul_mem (h 3) (hx _)) (hx _)) (K.mul_mem (h 4) (hx _))
  exact K.zero_mem

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {M R : GapVector → GapArray}

theorem root_mem_parameters (x : GapVector) {u : ℝ}
    (hu : (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)).charpoly.eval u = 0) :
    IsAlgebraic (parameterField x) u := by
  let A := fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)
  let B : Matrix (Rigid.Site n) (Rigid.Site n) (parameterField x) :=
    Matrix.of fun i j => ⟨A i j,field_entry_mem x i j⟩
  have he : B.map (algebraMap (parameterField x) ℝ) = A := rfl
  refine ⟨B.charpoly,B.charpoly_monic.ne_zero,?_⟩
  rw [← Polynomial.eval_map_algebraMap,← Matrix.charpoly_map,he]
  exact hu

namespace InverseChart

variable (T : InverseChart r f M R x)

theorem independent_params (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z) :
    AlgebraicIndependent ℚ (T.params z) := by
  have hr (i) := root_mem_parameters (T.params z) ((T.good z hz).2.2 i)
  refine (independent_change (x := T.params z) hi ?_).1
  intro i
  have he := congrFun (T.right z hz) i
  rw [← he]
  exact (hr (f (some i))).sub (hr (f none))

theorem normalized_roots (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (i : Rigid.Site n) :
    IsAlgebraic (normalizedField (T.params z)) (r (T.params z) i / T.params z 3) := by
  rw [div_eq_mul_inv,mul_comm]
  exact normalized_root ((T.independent_params hz hi).ne_zero 3)
    (Fin.val : Rigid.Site n → ℕ) (2*n+1) _ ((T.good z hz).2.2 i)

theorem to_relative (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z) {u : ℝ}
    (hu : IsAlgebraic (normalizedField (T.params z)) (u / T.params z 3)) :
    IsAlgebraic (relativeField z) (u / z 7) := by
  refine relative_of_normalized ((T.independent_params hz hi).ne_zero 3) hi ?_ hu
  intro i
  have he := congrFun (T.right z hz) i
  rw [← he,selected,sub_div]
  exact (T.normalized_roots hz hi (f (some i))).sub (T.normalized_roots hz hi (f none))

theorem relative_unused (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (j : Unused f) : IsAlgebraic (relativeField z) (T.chart.unused z j / z 7) := by
  apply T.to_relative hz hi
  rw [T.unused_eq,Function.comp_apply,other,sub_div]
  exact (T.normalized_roots hz hi j.val).sub (T.normalized_roots hz hi (f none))

end InverseChart
end SynchronousBinary.Tsirelson.AppendixA
