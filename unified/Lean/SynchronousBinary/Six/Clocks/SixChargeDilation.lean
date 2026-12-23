import SynchronousBinary.Six.Clocks.SixChargeCompression

/-! Naimark dilation with the exact support charge. The unused complement of each
support is assigned to one zero-cost outcome; it is killed by the square-root
column, so no comparison of unnormalized corners is needed on the source side. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open Matrix MatrixAnalysis
open scoped ComplexOrder
variable {I A : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def cell (T : SupportedEffects I A) (skip i j : I) : A :=
  (if i=j then T.cover j else 0) + (if i=skip then 1-T.cover j else 0)

omit [StarOrderedRing A] in
private theorem cell_proj (T : SupportedEffects I A) (skip i j : I) : IsStarProjection (cell T skip i j) := by
  unfold cell
  split_ifs <;> first
    | simpa only [add_zero] using T.projection j
    | simpa only [zero_add] using (T.projection j).one_sub
    | simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_sub_assoc,
        add_comm (T.cover j) 1] using (IsStarProjection.one A)
    | simp

private def liftedPVM (T : SupportedEffects I A) (skip : I) : Resolution I (Matrix I I A) where
  proj i := diagonal (cell T skip i)
  idem i := by
    rw [diagonal_mul_diagonal]; congr 1; funext j; exact (cell_proj T skip i j).isIdempotentElem.eq
  orth i j hij := by
    rw [diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext k
    by_cases hi : i=k <;> by_cases hj : j=k <;> by_cases hs : i=skip <;> by_cases h' : j=skip <;>
      simp_all [cell, (T.projection k).mul_one_sub_self, (T.projection k).one_sub_mul_self]
  total := by
    ext j k
    by_cases he : j=k
    · subst k; simp [Matrix.sum_apply, cell, Finset.sum_add_distrib]
    · simp [Matrix.sum_apply, diagonal, he]
  selfAdjoint i := by
    change (diagonal (cell T skip i))ᴴ = _
    rw [diagonal_conjTranspose]; congr 1; funext j; exact (cell_proj T skip i j).isSelfAdjoint.star_eq

omit [DecidableEq I] in
private lemma cover_fixes_sqrt (T : SupportedEffects I A) (i : I) :
    T.cover i * CFC.sqrt (T.effect i) = CFC.sqrt (T.effect i) := by
  let d := CFC.sqrt (T.effect i)
  let q := 1-T.cover i
  have sq : star q = q := (T.projection i).one_sub.isSelfAdjoint.star_eq
  have sd : star d = d := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hz : q*T.effect i = 0 := by rw [sub_mul, one_mul, T.fixes, sub_self]
  have h : q*d = 0 := (CStarRing.mul_star_self_eq_zero_iff _).mp (by
    rw [star_mul, sq, sd, ← mul_assoc, mul_assoc q d d, CFC.sqrt_mul_sqrt_self _ (T.positive i), hz, zero_mul])
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

private def coord (i : I) : Matrix I I A := diagonal (fun j => if i=j then 1 else 0)

omit [Fintype I] [PartialOrder A] [StarOrderedRing A] in
private theorem coord_single (i : I) : coord (A := A) i = single i i 1 := by
  ext j k
  by_cases hj : i=j <;> by_cases hk : i=k <;> by_cases he : j=k <;> simp_all [coord, diagonal, single]

private theorem adjust (T : SupportedEffects I A) (skip i : I) :
    povmBlockProjection T.effect*(liftedPVM T skip).proj i = povmBlockProjection T.effect*coord i := by
  have hl : (liftedPVM T skip).proj i * povmBlockProjection T.effect = coord i * povmBlockProjection T.effect := by
    ext j k
    change (diagonal (cell T skip i) * povmBlockProjection T.effect) j k =
      (diagonal (fun l => if i=l then (1:A) else 0) * povmBlockProjection T.effect) j k
    rw [diagonal_mul, diagonal_mul]
    dsimp only [povmBlockProjection]
    rw [← mul_assoc, ← mul_assoc]
    simp only [cell, add_mul]
    have h0 : (1-T.cover j)*CFC.sqrt (T.effect j) = 0 := by rw [sub_mul,one_mul,cover_fixes_sqrt,sub_self]
    by_cases hi : i=j <;> by_cases hs : i=skip <;> simp [hi, hs, h0, cover_fixes_sqrt]
  have hC := (povmBlockProjection_isProjection T.effect T.positive T.total).isSelfAdjoint.star_eq
  have he : star (coord (A := A) i) = coord i := by rw [coord_single]; simp [Matrix.star_eq_conjTranspose]
  simpa only [star_mul, hC, he, ((liftedPVM T skip).selfAdjoint i).star_eq] using congrArg star hl

private theorem dilation_scores (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (tr : ∀ a b, ρ (a*b)=ρ (b*a))
    (T : SupportedEffects I A) (skip : I) (w : Moments I) (l c : I → ℝ) (hc : c skip=0) (B : ℝ) :
    partitionScore (ampTrace ρ) (liftedPVM T skip) (povmBlockProjection T.effect) w (fun i => l i-B) c =
      (Fintype.card I : ℝ)⁻¹ * (effectScore (realPartTrace ρ.toLinearMap) T w l c - B) := by
  let C := povmBlockProjection T.effect
  let F := liftedPVM T skip
  let τ := realPartTrace ρ.toLinearMap
  let z := (Fintype.card I : ℝ)⁻¹
  have adj (i) : C * F.proj i = C*coord i := adjust T skip i
  have hs := (povmBlockProjection_isProjection T.effect T.positive T.total).isSelfAdjoint.isHermitian.eq
  have cross (i j) : ampTrace ρ (C*F.proj i*C*F.proj j) = z*τ (T.effect i*T.effect j) := by
    rw [mul_assoc (C*F.proj i), adj, adj]
    rw [mul_assoc C (coord i), (ampTrace_cyclic ρ tr) C, ← mul_assoc (coord i) C (coord j)]
    rw [coord_single, coord_single]
    have E : (∑ k, ρ (((single i i 1*C*single j j 1*C) : Matrix I I A) k k)) = ρ (C i j * C j i) :=
      coordinate_trace_pairing ρ.toLinearMap.toAddMonoidHom C i j
    have hkl : star (C i j) = C j i := congrFun (congrFun hs j) i
    change z*(∑ k, ρ (((single i i 1*C*single j j 1*C) : Matrix I I A) k k)).re = _
    rw [E, tr, ← hkl, show ρ (star (C i j)*C i j) = ρ (T.effect i*T.effect j) from
      povmBlockProjection_pairing ρ tr _ T.positive i j]
    rfl
  have marg (i) : ampTrace ρ (C*F.proj i) = z*τ (T.effect i) := by
    rw [adj]
    change z*(∑ k, ρ ((C*diagonal (fun j => if i=j then (1:A) else 0)) k k)).re = _
    simp only [mul_diagonal, mul_ite, mul_one, mul_zero, apply_ite ρ, map_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [show C i i = T.effect i from povmBlockProjection_diagonal _ T.positive i]; rfl
  have cost (i) : c i*ampTrace ρ (F.proj i) = c i*(z*τ (T.cover i)) := by
    by_cases hi : i=skip
    · simp [hi,hc]
    · change c i*(z*(∑ j, ρ (diagonal (cell T skip i) j j)).re) = _
      simp [cell,hi,apply_ite,τ,realPartTrace]
  have tot : ∑ i, τ (T.effect i) = 1 := by rw [← map_sum, T.total]; change (ρ 1).re = 1; rw [hρ]; rfl
  rw [mul_sub]
  change (∑ i,∑ j,w i j*ampTrace ρ (C*F.proj i*C*F.proj j)) + (∑ i,(l i-B)*ampTrace ρ (C*F.proj i)) - (∑ i,c i*ampTrace ρ (F.proj i)) = z*effectScore τ T w l c - z*B
  simp only [cross,marg,cost,effectScore,mul_add,mul_sub,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,
    ← mul_assoc, mul_comm _ z]
  have hB : (∑ i, z*B*τ (T.effect i)) = z*B := by rw [← Finset.mul_sum,tot,mul_one]
  rw [hB]; ring

/-- The quotient comparison implies the support-charge comparison (with one
unused zero-charge label), in the actual finite and matrix models. -/
theorem QuotientComparison.charge (h : QuotientComparison) : ChargeComparison := by
  intro I _ a b f order l c hc zero M T B win
  classical
  obtain ⟨j, hj⟩ := zero
  let : Nonempty I := ⟨j⟩
  let w := quotientWeight a b f
  let F := liftedPVM T j
  let C := povmBlockProjection T.effect
  let L (i : I) := l i-B
  obtain ⟨M', φ, hφ⟩ := represent_amp (J := I) M.algebra M.trace M.normalized M.cyclic
  let G : Resolution I M'.algebra.toStarSubalgebra := {
    proj i := φ (F.proj i)
    idem i := by rw [← map_mul, F.idem]
    orth i k hik := by rw [← map_mul, F.orth _ _ hik, map_zero]
    total := by rw [← map_sum, F.total, map_one]
    selfAdjoint i := (F.selfAdjoint i).map φ }
  have sc := dilation_scores M.trace M.normalized M.cyclic T j w l c hj B
  have s : 0 < partitionScore (realPartTrace M'.trace.toLinearMap) G (φ C) w L c := by
    change 0 < (∑ i,∑ k,w i k*(M'.trace (φ C*φ (F.proj i)*φ C*φ (F.proj k))).re) +
      (∑ i,L i*(M'.trace (φ C*φ (F.proj i))).re) - ∑ i,c i*(M'.trace (φ (F.proj i))).re
    simp only [← map_mul, hφ]
    exact (lt_of_lt_of_eq (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (sub_pos.mpr win)) sc.symm)
  obtain ⟨d, hd, E, p, hp, hs⟩ := h I a b f order L c M' G (φ C) ((povmBlockProjection_isProjection _ T.positive T.total).map φ) 0 s
  exact compress_partition_score hd E p hp w l c hc B hs

end SynchronousBinary.Six
