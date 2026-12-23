import SynchronousBinary.Shared.Analysis.PartialIsometryOrder

/-! Orthogonal addition extends a partial isometry inside prescribed corners. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

lemma projection_orthogonal_of_le_sub (P I J : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hI : IsStarProjection I) (hJ : IsStarProjection J)
    (hIP : I≤P) (hJPI : J≤P-I) : I*J=0 := by
  have hIPm := (hI.le_iff_mul_eq_left hP).mp hIP
  have hd := hI.sub_of_mul_eq_left hP hIPm
  have hdJ := (hJ.le_iff_mul_eq_right hd).mp hJPI
  calc
    _=I*((P-I)*J) := by rw [hdJ]
    _=(I*P-I*I)*J := by rw [←mul_assoc,mul_sub]
    _=0 := by rw [hIPm,hI.isIdempotentElem.eq,sub_self,zero_mul]

namespace PartialIsometry

lemma mul_initial (V : PartialIsometry M) : V.val*V.initial=V.val := V.triple

lemma final_mul (V : PartialIsometry M) : V.final*V.val=V.val := by
  change (V.val*star V.val)*V.val=V.val
  rw [mul_assoc,V.triple]

lemma orthogonal_cross (V U : PartialIsometry M)
    (hi : V.initial*U.initial=0) (hf : V.final*U.final=0) :
    star V.val*U.val=0 ∧ V.val*star U.val=0 := by
  have hs : star V.val*V.final=star V.val := by
    simpa only [star_mul,star_star,V.final_projection.isSelfAdjoint.star_eq] using congrArg star V.final_mul
  have ht : U.initial*star U.val=star U.val := by
    simpa only [star_mul,star_star,U.initial_projection.isSelfAdjoint.star_eq] using congrArg star U.mul_initial
  constructor
  · calc
      _=(star V.val*V.final)*(U.final*U.val) := by rw [hs,U.final_mul]
      _=star V.val*(V.final*U.final)*U.val := by noncomm_ring
      _=0 := by rw [hf,mul_zero,zero_mul]
  · calc
      _=(V.val*V.initial)*(U.initial*star U.val) := by rw [V.mul_initial,ht]
      _=V.val*(V.initial*U.initial)*star U.val := by noncomm_ring
      _=0 := by rw [hi,mul_zero,zero_mul]

theorem orthogonal_add (V U : PartialIsometry M)
    (hi : V.initial*U.initial=0) (hf : V.final*U.final=0) :
    ∃ W : PartialIsometry M, W.val=V.val+U.val ∧
      W.initial=V.initial+U.initial ∧ W.final=V.final+U.final ∧ V≤W := by
  obtain ⟨hVU,hVsU⟩ := orthogonal_cross V U hi hf
  have hUV : star U.val*V.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hVU
  have hUsV : U.val*star V.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hVsU
  have hg : star (V.val+U.val)*(V.val+U.val)=V.initial+U.initial := by
    simp only [star_add,add_mul,mul_add,hVU,hUV,add_zero,zero_add]
    rfl
  have hfg : (V.val+U.val)*star (V.val+U.val)=V.final+U.final := by
    simp only [star_add,add_mul,mul_add,hVsU,hUsV,add_zero,zero_add]
    rfl
  have hvu : V.val*U.initial=0 := by change V.val*(star U.val*U.val)=0; rw [←mul_assoc,hVsU,zero_mul]
  have huv : U.val*V.initial=0 := by change U.val*(star V.val*V.val)=0; rw [←mul_assoc,hUsV,zero_mul]
  let W : PartialIsometry M := ⟨V.val+U.val,by
    rw [hg,add_mul,mul_add,mul_add,V.mul_initial,U.mul_initial,hvu,huv,add_zero,zero_add]⟩
  refine ⟨W,rfl,hg,hfg,?_,?_⟩
  · change V.initial≤star (V.val+U.val)*(V.val+U.val)
    rw [hg]
    exact le_add_of_nonneg_right U.initial_projection.nonneg
  · change (V.val+U.val)*V.initial=V.val
    rw [add_mul,V.mul_initial,huv,add_zero]

theorem corner_extension (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (V U : PartialIsometry M) (hVi : V.initial≤Q) (hVf : V.final≤P)
    (hUi : U.initial≤Q-V.initial) (hUf : U.final≤P-V.final) (hU : U.val≠0) :
    ∃ W : PartialIsometry M, W.initial≤Q ∧ W.final≤P ∧ V≤W ∧ W≠V := by
  have hi := projection_orthogonal_of_le_sub Q V.initial U.initial hQ V.initial_projection U.initial_projection hVi hUi
  have hf := projection_orthogonal_of_le_sub P V.final U.final hP V.final_projection U.final_projection hVf hUf
  obtain ⟨W,hW,hWi,hWf,hle⟩ := orthogonal_add V U hi hf
  refine ⟨W,?_,?_,hle,?_⟩
  · rw [hWi]
    have hh := add_le_add_left hUi V.initial
    convert hh using 1 <;> abel
  · rw [hWf]
    have hh := add_le_add_left hUf V.final
    convert hh using 1 <;> abel
  · intro he
    have hz : V.val+U.val=V.val := hW.symm.trans (congrArg PartialIsometry.val he)
    exact hU (add_left_cancel (hz.trans (add_zero V.val).symm))

end PartialIsometry
end SynchronousBinary.VonNeumannOrder
