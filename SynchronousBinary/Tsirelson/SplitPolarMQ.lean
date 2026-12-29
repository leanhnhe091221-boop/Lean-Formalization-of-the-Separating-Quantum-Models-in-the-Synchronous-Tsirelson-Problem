import SynchronousBinary.Tsirelson.SplitPolar
import SynchronousBinary.Tsirelson.WeightedDiagonal
import SynchronousBinary.MatrixUltraproductFactor

/-! Quantitative polar transport in the same matrix tracial quotient as the
comparison variables in Lemma 5.2. The quotient may have bounded dimensions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace SynchronousBinary.Tsirelson.Split
open Filter MatrixAnalysis
open Weighted (MQ utrace)
open scoped ComplexOrder

theorem polar_correct_mq (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (P Q : MQ d) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (heq : utrace d hd P = utrace d hd Q) (X : MQ d) (hX : Q*X*P = X) :
    ∃ V : MQ d, star V * V = P ∧ V * star V = Q ∧ Q*V*P=V ∧
      (utrace d hd (star (V-X)*(V-X))).re ≤
        (utrace d hd (star (star X*X-P)*(star X*X-P))).re := by
  obtain ⟨M,τ,F,hf,_,ht,ha,_,hF⟩ := exists_normal_matrix_ultraproduct_factor d hd
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  have htr (x : MQ d) : τ (F x) = utrace d hd x := hF x
  obtain ⟨v,hi,he,hc,hb⟩ := polar_correct M hf τ ht ha (F P) (F Q)
    (hP.map F.toStarAlgHom) (hQ.map F.toStarAlgHom)
    (by rw [htr,htr,heq]) (F X) (by rw [← map_mul,← map_mul,hX])
  refine ⟨F.symm v,?_,?_,?_,?_⟩
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm hi
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm he
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm hc
  · rw [← htr,← htr]
    simpa only [map_mul,map_star,map_sub,F.apply_symm_apply] using hb

theorem polar_match_mq (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (P Q : MQ d) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (heq : utrace d hd P = utrace d hd Q) :
    ∃ U : MQ d, star U*U = 1 ∧ U*star U = 1 ∧ U*P*star U = Q ∧
      (utrace d hd (star (U-1)*(U-1))).re ≤ 4 * (utrace d hd (star (P-Q)*(P-Q))).re := by
  obtain ⟨M,τ,F,hf,_,ht,ha,_,hF⟩ := exists_normal_matrix_ultraproduct_factor d hd
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  have htr (x : MQ d) : τ (F x) = utrace d hd x := hF x
  obtain ⟨v,hi,he,hc,hb⟩ := polar_match M hf τ ht ha (F P) (F Q)
    (hP.map F.toStarAlgHom) (hQ.map F.toStarAlgHom) (by rw [htr,htr,heq])
  refine ⟨F.symm v,?_,?_,?_,?_⟩
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm hi
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm he
  · simpa only [map_mul,map_star,map_one,F.symm_apply_apply] using congrArg F.symm hc
  · rw [← htr,← htr]
    simpa only [map_mul,map_star,map_sub,map_one,F.apply_symm_apply] using hb

section Symmetry
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

private def positiveHalf (T : A) := (1/2 : ℂ) • (1 + T)

omit [StarRing A] [StarModule ℂ A] in
private theorem positiveHalf_double (T : A) :
    positiveHalf T + positiveHalf T = 1 + T := by
  rw [positiveHalf,← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul]

private theorem positiveHalf_projection (T : A) (ht : IsSelfAdjoint T) (ht2 : T*T=1) :
    IsStarProjection (positiveHalf T) := by
  constructor
  · change positiveHalf T * positiveHalf T = _
    have he : (1 + T) * (1 + T) = (1 + T) + (1 + T) := by
      noncomm_ring [ht2]
    unfold positiveHalf
    rw [smul_mul_smul_comm,he,smul_add,← add_smul]
    congr 1
    norm_num
  · change star (positiveHalf T) = _
    simp [positiveHalf,star_smul,ht.star_eq]

omit [StarModule ℂ A] in
private theorem positiveHalf_conj {T S U : A} (hu : U*star U = 1)
    (h : U * positiveHalf T * star U = positiveHalf S) : U*T*star U = S := by
  have he := congrArg (fun x : A => x+x) h
  change U * positiveHalf T * star U + U * positiveHalf T * star U =
    positiveHalf S + positiveHalf S at he
  rw [← add_mul,← mul_add,positiveHalf_double,positiveHalf_double,mul_add,mul_one,add_mul,hu] at he
  exact add_left_cancel he

omit [StarModule ℂ A] in
private theorem positiveHalf_dist (σ : A →ₗ[ℂ] ℂ) (T S : A) :
    4 * (σ (star (positiveHalf T-positiveHalf S)*(positiveHalf T-positiveHalf S))).re =
      (σ (star (T-S)*(T-S))).re := by
  let D := positiveHalf T-positiveHalf S
  have he : D+D = T-S := by
    unfold D
    rw [sub_add_sub_comm,positiveHalf_double,positiveHalf_double,add_sub_add_left_eq_sub]
  rw [← he,star_add,add_mul,mul_add,map_add,map_add,Complex.add_re,Complex.add_re]
  change 4 * (σ (star D * D)).re = _
  ring

end Symmetry

/-- Matching trace-equal symmetries costs at most their L² distance, by
matching their positive projections and accounting for the factor of two. -/
theorem polar_match_symm_mq_sharp (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (T S : MQ d) (ht : IsSelfAdjoint T) (hs : IsSelfAdjoint S)
    (ht2 : T*T = 1) (hs2 : S*S = 1) (heq : utrace d hd T = utrace d hd S) :
    ∃ U : MQ d, star U*U = 1 ∧ U*star U = 1 ∧ U*T*star U = S ∧
      (utrace d hd (star (U-1)*(U-1))).re ≤ (utrace d hd (star (T-S)*(T-S))).re := by
  have he : utrace d hd (positiveHalf T) = utrace d hd (positiveHalf S) := by
    simp only [positiveHalf,map_smul,map_add,heq]
  obtain ⟨U,hi,hf,hc,hb⟩ := polar_match_mq d hd _ _
    (positiveHalf_projection T ht ht2) (positiveHalf_projection S hs hs2) he
  exact ⟨U,hi,hf,positiveHalf_conj hf hc,hb.trans_eq (positiveHalf_dist _ _ _)⟩

theorem polar_match_symm_mq (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (T S : MQ d) (ht : IsSelfAdjoint T) (hs : IsSelfAdjoint S)
    (ht2 : T*T = 1) (hs2 : S*S = 1) (heq : utrace d hd T = utrace d hd S) :
    ∃ U : MQ d, star U*U = 1 ∧ U*star U = 1 ∧ U*T*star U = S ∧
      (utrace d hd (star (U-1)*(U-1))).re ≤ 4 * (utrace d hd (star (T-S)*(T-S))).re := by
  obtain ⟨U,hi,hf,hc,hb⟩ := polar_match_symm_mq_sharp d hd T S ht hs ht2 hs2 heq
  refine ⟨U,hi,hf,hc,hb.trans ?_⟩
  have hpos : 0 ≤ (utrace d hd (star (T-S)*(T-S))).re :=
    matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ) _
  linarith

end SynchronousBinary.Tsirelson.Split
