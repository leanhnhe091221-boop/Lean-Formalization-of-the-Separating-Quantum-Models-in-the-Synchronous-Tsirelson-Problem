import SynchronousBinary.Tsirelson.ArithmeticHomogeneous

/-! Irreducibility after clearing the common denominator of a primitive
element. The coefficient field is evaluated at a generic real point. -/
set_option autoImplicit false
noncomputable section

namespace SynchronousBinary.Tsirelson.Word
open Polynomial

def parameterField (ξ : GapVector) := IntermediateField.adjoin ℚ (Set.range ξ)

def parameterEmbedding (ξ : GapVector) (i : Fin 8) : parameterField ξ :=
  ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

def evK (ξ : GapVector) : GapPolynomial →+* parameterField ξ :=
  (MvPolynomial.aeval (parameterEmbedding ξ)).toRingHom

def evReal (ξ : GapVector) : GapPolynomial →+* ℝ := (MvPolynomial.aeval ξ).toRingHom

theorem evK_compat (ξ : GapVector) :
    (algebraMap (parameterField ξ) ℝ).comp (evK ξ) = evReal ξ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evK,evReal]
  · intro i
    simp [evK,evReal,parameterEmbedding]

theorem evReal_integral (ξ : GapVector) :
    (evReal ξ).comp (MvPolynomial.map (Int.castRingHom ℚ)) = evalZ ξ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evReal,evalZ]
  · intro i
    simp [evReal,evalZ]

theorem evalZ_mem (ξ : GapVector) (A : IntGapPolynomial) : evalZ ξ A ∈ parameterField ξ := by
  rw [← evReal_integral, ← evK_compat]
  exact (evK ξ (MvPolynomial.map (Int.castRingHom ℚ) A)).property

theorem evReal_aeval (ξ : GapVector) (P : Polynomial GapPolynomial) (x : ℝ) :
    aeval x (P.map (evK ξ)) = (P.map (evReal ξ)).eval x := by
  rw [← eval_map_algebraMap,Polynomial.map_map,evK_compat]

private theorem root_degree {ξ : GapVector} {θ b : ℝ}
    (hb : b ∈ parameterField ξ) (hb' : b ≠ 0)
    (p : Polynomial GapPolynomial) (hp : p.Monic)
    (he : (p.map (evReal ξ)).eval (b * θ) = 0) :
    (minpoly (parameterField ξ) θ).natDegree ≤ p.natDegree := by
  let t : parameterField ξ := ⟨b,hb⟩
  have ht : t ≠ 0 := fun hz => hb' (congrArg Subtype.val hz)
  let q := (p.map (evK ξ)).comp (C t * X)
  have hq : aeval θ q = 0 := by
    unfold q
    rw [aeval_comp,_root_.map_mul,aeval_C,aeval_X,evReal_aeval]
    exact he
  have hd : q.natDegree = p.natDegree := by
    unfold q
    rw [natDegree_comp,natDegree_C_mul ht,natDegree_X,mul_one,hp.natDegree_map]
  have hn : q ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    rw [hp.natDegree_eq_zero.mp hd.symm,Polynomial.map_one,eval_one] at he
    exact one_ne_zero he
  rw [← hd]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hn hq)

theorem irreducible_scaled {ξ : GapVector} {θ b : ℝ}
    (hb : b ∈ parameterField ξ) (hb' : b ≠ 0)
    (p : Polynomial GapPolynomial) (hp : p.Monic)
    (he : (p.map (evReal ξ)).eval (b * θ) = 0)
    (hd : p.natDegree = (minpoly (parameterField ξ) θ).natDegree) (hD : p.natDegree ≠ 0) :
    Irreducible p := by
  rw [hp.irreducible_iff_natDegree]
  refine ⟨fun h => hD (by rw [h,natDegree_one]),?_⟩
  intro f g hf hg hfg
  have hsum := hf.natDegree_mul hg
  rw [hfg,hd] at hsum
  rw [← hfg,Polynomial.map_mul,eval_mul] at he
  rcases mul_eq_zero.mp he with h | h
  · have := root_degree hb hb' f hf h
    omega
  have := root_degree hb hb' g hg h
  omega

end SynchronousBinary.Tsirelson.Word
