import SynchronousBinary.FactorProjectionEquivalence

/-!
# Polar correction in the proof of Lemma 5.2

Extend the polar part of a corner operator only on its missing supports.
The Gram error bounds the squared distance, even with nontrivial kernel.
For projection matching, use the two orthogonal corners separately.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace SynchronousBinary.Tsirelson.Split
open VonNeumannOrder VonNeumannFactor OperatorSupport
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Completion of the polar part in a prescribed rectangular corner.
The initial and final projections can have any common trace. -/
theorem polar_extend (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heq : τ P = τ Q)
    (X : M.toStarSubalgebra) (hX : Q*X*P = X) :
    ∃ V : M.toStarSubalgebra, star V * V = P ∧ V * star V = Q ∧ V * P = V ∧
      Q * V = V ∧ V * CFC.abs X = X ∧ P * CFC.abs X = CFC.abs X := by
  obtain ⟨v,hv,hi,hf,ht⟩ := polar_supported M X
  let a : PartialIsometry M := ⟨v,by rw [hi,ht]⟩
  have hXP : X * P = X := by
    calc
      _ = Q * X * P * P := by rw [hX]
      _ = _ := by rw [mul_assoc,hP.isIdempotentElem.eq,hX]
  have hQX : Q * X = X := by
    calc
      _ = Q * (Q * X * P) := by rw [hX]
      _ = _ := by rw [← mul_assoc,← mul_assoc,hQ.isIdempotentElem.eq,hX]
  have hPX : P * star X = star X := by
    simpa only [star_mul,hP.isSelfAdjoint.star_eq] using congrArg star hXP
  have ha : a.initial ≤ P := by
    change star v * v ≤ P
    rw [hi]
    exact leftSupport_minimal (star (X : H →L[ℂ] H)) (P : H →L[ℂ] H)
      (hP.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hPX)
  have hb : a.final ≤ Q := by
    change v * star v ≤ Q
    rw [hf]
    exact leftSupport_minimal (X : H →L[ℂ] H) (Q : H →L[ℂ] H)
      (hQ.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hQX)
  have dP := (a.initial_projection.le_iff_sub hP).mp ha
  have dQ := (a.final_projection.le_iff_sub hQ).mp hb
  have hd : τ (Q - a.final) = τ (P - a.initial) := by
    rw [map_sub,map_sub,heq]
    exact congrArg (fun z => τ Q - z) (htr v (star v))
  obtain ⟨b,bi,bf,bt⟩ := equal_trace_projection_equivalence M hfactor τ htr hfaith
    _ _ dQ dP hd
  let c : PartialIsometry M := ⟨b,bt⟩
  have ci : c.initial = P - a.initial := bi
  have cf : c.final = Q - a.final := bf
  have hci := projection_orthogonal_of_le_sub P a.initial c.initial hP
    a.initial_projection c.initial_projection ha ci.le
  have hcf := projection_orthogonal_of_le_sub Q a.final c.final hQ
    a.final_projection c.final_projection hb cf.le
  obtain ⟨u,_,ui,uf,au⟩ := PartialIsometry.orthogonal_add a c hci hcf
  rw [ci,add_comm,sub_add_cancel] at ui
  rw [cf,add_comm,sub_add_cancel] at uf
  have hA : a.initial * CFC.abs X = CFC.abs X := by
    change star v * v * CFC.abs X = _
    rw [hi,← support_abs M X,support_mul]
  refine ⟨u.val,ui,uf,?_,?_,?_,?_⟩
  · rw [← ui,u.mul_initial]
  · rw [← uf,u.final_mul]
  · calc
      _ = u.val * (a.initial * CFC.abs X) := by rw [hA]
      _ = a.val * CFC.abs X := by rw [← mul_assoc,au.2]
      _ = _ := hv
  · calc
      _ = P * (a.initial * CFC.abs X) := by rw [hA]
      _ = _ := by rw [← mul_assoc,(a.initial_projection.le_iff_mul_eq_right hP).mp ha,hA]

section Order
variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- Operator form of the scalar bound |x − 1| ≤ |x² − 1| for x ≥ 0.
Factoring through 1 + x avoids a spectral gap assumption. -/
theorem polar_gram_bound (P V X R : A) (hP : IsStarProjection P)
    (hV : star V * V = P) (hv : V * P = V) (hR : 0 ≤ R) (hPR : P * R = R)
    (hX : V * R = X) (hsq : R * R = star X * X) :
    star (V-X) * (V-X) ≤ star (star X*X-P) * (star X*X-P) := by
  let B := R - P
  have hRP : R * P = R := by
    simpa only [star_mul,hP.isSelfAdjoint.star_eq,hR.isSelfAdjoint.star_eq]
      using congrArg star hPR
  have hPB : P * B = B := by unfold B; rw [mul_sub,hPR,hP.isIdempotentElem.eq]
  have hVB : V - X = -(V * B) := by unfold B; rw [mul_sub,hX,hv,neg_sub]
  have hRB : star X*X - P = (1 + R) * B := by
    unfold B
    rw [add_mul,one_mul,mul_sub,hRP,hsq]
    abel
  rw [hVB,hRB,star_neg,neg_mul_neg,star_mul,star_mul]
  have hleft : star B * star V * (V * B) = star B * B := by
    rw [← mul_assoc,mul_assoc (star B),hV,mul_assoc,hPB]
  rw [hleft]
  have hn := star_left_conjugate_nonneg
    (add_nonneg (add_nonneg hR hR) (star_mul_self_nonneg R)) B
  apply sub_nonneg.mp
  convert hn using 1
  rw [star_add,star_one,hR.isSelfAdjoint.star_eq]
  noncomm_ring

end Order

/-- L² correction of the off-diagonal Pauli block by a full corner isometry. -/
theorem polar_correct (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heq : τ P = τ Q)
    (X : M.toStarSubalgebra) (hX : Q*X*P = X) :
    ∃ V : M.toStarSubalgebra, star V * V = P ∧ V * star V = Q ∧ Q*V*P=V ∧
      (τ (star (V-X)*(V-X))).re ≤ (τ (star (star X*X-P)*(star X*X-P))).re := by
  obtain ⟨V,hi,hf,hv,hq,hx,hr⟩ := polar_extend M hfactor τ htr hfaith P Q hP hQ heq X hX
  refine ⟨V,hi,hf,by rw [hq,hv],?_⟩
  exact (Complex.le_def.mp (τ.monotone (polar_gram_bound P V X _ hP hi hv
    (CFC.abs_nonneg X) hr hx (CFC.abs_mul_abs X)))).1


section Projection
variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- Compression of a projection is a contraction in the corner. -/
private theorem gram_compression (P Q : A) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    star (star (Q*P)*(Q*P)-P) * (star (Q*P)*(Q*P)-P) ≤ P-P*Q*P := by
  have hself : star (Q*P)*(Q*P) = P*Q*P := by
    rw [star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq,
      ← mul_assoc,mul_assoc P,hQ.isIdempotentElem.eq]
  rw [hself]
  apply sub_nonneg.mp
  have h := star_left_conjugate_nonneg hP.one_sub.nonneg (Q*P)
  convert h using 1
  simp only [star_sub,star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
  have pp (z : A) : P * (P * z) = P * z := by rw [← mul_assoc,hP.isIdempotentElem.eq]
  have qq (z : A) : Q * (Q * z) = Q * z := by rw [← mul_assoc,hQ.isIdempotentElem.eq]
  noncomm_ring [hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq,pp,qq]

private theorem polar_column_error (P Q V : A) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hq : Q*V=V)
    (hb : star (V-Q*P)*(V-Q*P) ≤ star (star (Q*P)*(Q*P)-P)*(star (Q*P)*(Q*P)-P)) :
    star (V-P)*(V-P) ≤ (P-P*Q*P) + (P-P*Q*P) := by
  have hs : star V * Q = star V := by
    simpa only [star_mul,hQ.isSelfAdjoint.star_eq] using congrArg star hq
  have hc : star (V-P)*(V-P) = star (V-Q*P)*(V-Q*P) + (P-P*Q*P) := by
    simp only [star_sub,star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
    have qq (z : A) : Q * (Q * z) = Q * z := by rw [← mul_assoc,hQ.isIdempotentElem.eq]
    have svq (z : A) : star V * (Q * z) = star V * z := by rw [← mul_assoc,hs]
    noncomm_ring [hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq,hq,hs,qq,svq]
  rw [hc]
  exact add_le_add_left (hb.trans (gram_compression P Q hP hQ)) _

private theorem add_gram_bound (A₁ A₂ : A) :
    star (A₁+A₂)*(A₁+A₂) ≤ (star A₁*A₁ + star A₂*A₂) + (star A₁*A₁ + star A₂*A₂) := by
  apply sub_nonneg.mp
  convert star_mul_self_nonneg (A₁-A₂) using 1
  rw [star_add,star_sub]
  noncomm_ring

end Projection

private theorem polar_column (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heq : τ P = τ Q) :
    ∃ v : PartialIsometry M, v.initial = P ∧ v.final = Q ∧
      star (v.val-P)*(v.val-P) ≤ (P-P*Q*P) + (P-P*Q*P) := by
  have hx : Q*(Q*P)*P = Q*P := by
    rw [← mul_assoc Q,hQ.isIdempotentElem.eq,mul_assoc,hP.isIdempotentElem.eq]
  obtain ⟨V,hi,hf,hv,hq,he,hr⟩ := polar_extend M hfactor τ htr hfaith P Q hP hQ heq _ hx
  let v : PartialIsometry M := ⟨V,by rw [hi,hv]⟩
  refine ⟨v,hi,hf,?_⟩
  exact polar_column_error P Q V hP hQ hq
    (polar_gram_bound _ _ _ _ hP hi hv (CFC.abs_nonneg _) hr he (CFC.abs_mul_abs _))

/-- Simultaneous matching on the two orthogonal corners. The squared
distance to the identity is at most four times the squared projection
distance, with no assumption of invertibility of the overlap. -/
theorem polar_match (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heq : τ P = τ Q) :
    ∃ U : M.toStarSubalgebra, star U*U = 1 ∧ U*star U = 1 ∧ U*P*star U = Q ∧
      (τ (star (U-1)*(U-1))).re ≤ 4 * (τ (star (P-Q)*(P-Q))).re := by
  obtain ⟨v,vi,vf,hv⟩ := polar_column M hfactor τ htr hfaith P Q hP hQ heq
  obtain ⟨w,wi,wf,hw⟩ := polar_column M hfactor τ htr hfaith _ _ hP.one_sub hQ.one_sub
    (by rw [map_sub,map_sub,heq])
  obtain ⟨u,hu,ui,uf,le⟩ := PartialIsometry.orthogonal_add v w
    (by rw [vi,wi,hP.mul_one_sub_self]) (by rw [vf,wf,hQ.mul_one_sub_self])
  rw [vi,wi,add_comm,sub_add_cancel] at ui
  rw [vf,wf,add_comm,sub_add_cancel] at uf
  refine ⟨u.val,ui,uf,?_,?_⟩
  · have hup : u.val * P = v.val := by rw [← vi,le.2]
    have hs : P * star u.val = star v.val := by
      simpa only [star_mul,hP.isSelfAdjoint.star_eq] using congrArg star hup
    calc
      _ = u.val * P * P * star u.val := by rw [mul_assoc u.val P P,hP.isIdempotentElem.eq]
      _ = v.val * star v.val := by rw [hup,mul_assoc,hs]
      _ = _ := vf
  · let Z := star (P-Q)*(P-Q)
    let D := P-P*Q*P
    let E := (1-P)-(1-P)*(1-Q)*(1-P)
    have hde : D + E = Z := by
      unfold D E Z
      rw [star_sub,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
      noncomm_ring [hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq]
    have hsum : star (v.val-P)*(v.val-P) + star (w.val-(1-P))*(w.val-(1-P)) ≤ Z + Z := by
      refine (add_le_add hv hw).trans_eq ?_
      change D+D+(E+E) = Z+Z
      rw [← hde]
      abel
    have he : u.val - 1 = (v.val-P) + (w.val-(1-P)) := by rw [hu]; abel
    have hb : star (u.val-1)*(u.val-1) ≤ Z+Z+(Z+Z) := by
      rw [he]
      exact (add_gram_bound _ _).trans (add_le_add hsum hsum)
    refine (Complex.le_def.mp (τ.monotone hb)).1.trans_eq ?_
    change (τ (Z+Z+(Z+Z))).re = 4 * (τ Z).re
    simp only [map_add,Complex.add_re]
    ring

end SynchronousBinary.Tsirelson.Split
