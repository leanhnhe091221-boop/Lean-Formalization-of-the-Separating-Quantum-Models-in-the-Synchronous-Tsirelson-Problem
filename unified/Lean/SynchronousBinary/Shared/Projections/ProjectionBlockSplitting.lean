import SynchronousBinary.Shared.Projections.SpectralSylvesterDefinitions
import Mathlib.Tactic

/-! Same-sign and cross-sign block identities relative to an actual projection. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
variable {A : Type*} [CStarAlgebra A]

lemma diagonal_add_cross (E U : A) : diagonalPart E U+crossPart E U=U := by
  dsimp [diagonalPart,crossPart]
  noncomm_ring

lemma diagonalPart_commutes (E U : A) (hE : IsStarProjection E) :
    E*diagonalPart E U=diagonalPart E U*E := by
  have hh (X : A) : X*E*E=X*E := by rw [mul_assoc,hE.isIdempotentElem.eq]
  dsimp [diagonalPart]
  noncomm_ring [←mul_assoc,hE.isIdempotentElem.eq,hh]

lemma crossPart_identity (E U : A) (hE : IsStarProjection E) :
    E*crossPart E U+crossPart E U*E=crossPart E U := by
  have hh (X : A) : X*E*E=X*E := by rw [mul_assoc,hE.isIdempotentElem.eq]
  dsimp [crossPart]
  noncomm_ring [←mul_assoc,hE.isIdempotentElem.eq,hh]

lemma crossPart_eq_of_identity (E U : A) (hE : IsStarProjection E)
    (hU : E*U+U*E=U) : crossPart E U=U := by
  have hz : E*U*E=0 := by
    have hh := congrArg (fun X => E*X) hU
    have he : E*(E*U)=E*U := by rw [←mul_assoc,hE.isIdempotentElem.eq]
    rw [mul_add,he,←mul_assoc] at hh
    exact add_eq_left.mp hh
  dsimp [crossPart]
  simpa only [mul_sub,mul_one,sub_mul,one_mul,hz,sub_zero] using hU

lemma cross_commutator_diagonal (E K D : A) (hK : E*K+K*E=K) (hD : E*D=D*E) :
    E*(K*D-D*K)+(K*D-D*K)*E=K*D-D*K := by
  have hKD : E*(K*D)+(K*D)*E=K*D := by
    calc
      _=(E*K)*D+K*(D*E) := by simp only [mul_assoc]
      _=(E*K+K*E)*D := by rw [←hD]; noncomm_ring
      _=_ := by rw [hK]
  have hDK : E*(D*K)+(D*K)*E=D*K := by
    calc
      _=(E*D)*K+D*(K*E) := by simp only [mul_assoc]
      _=D*(E*K+K*E) := by rw [hD]; noncomm_ring
      _=_ := by rw [hK]
  calc
    _=(E*(K*D)+(K*D)*E)-(E*(D*K)+(D*K)*E) := by noncomm_ring
    _=_ := by rw [hKD,hDK]

lemma cross_product_commutes (E K O : A) (hK : E*K+K*E=K) (hO : E*O+O*E=O) :
    E*(K*O)=(K*O)*E := by
  have hk : E*K=K-K*E := eq_sub_of_add_eq hK
  have ho : E*O=O-O*E := eq_sub_of_add_eq hO
  calc
    _=(E*K)*O := (mul_assoc _ _ _).symm
    _=(K-K*E)*O := by rw [hk]
    _=K*O-K*(E*O) := by noncomm_ring
    _=(K*O)*E := by rw [ho]; noncomm_ring

lemma cross_commutator_commutes (E K O : A) (hK : E*K+K*E=K) (hO : E*O+O*E=O) :
    E*(K*O-O*K)=(K*O-O*K)*E := by
  rw [mul_sub,sub_mul,cross_product_commutes E K O hK hO,
    cross_product_commutes E O K hO hK]

lemma diagonalPart_selfAdjoint (E U : A) (hE : IsStarProjection E) (hU : IsSelfAdjoint U) :
    IsSelfAdjoint (diagonalPart E U) := by
  change star (diagonalPart E U)=diagonalPart E U
  simp only [diagonalPart,star_add,star_sub,star_one,star_mul,
    hE.isSelfAdjoint.star_eq,hU.star_eq,mul_assoc]

lemma crossPart_selfAdjoint (E U : A) (hE : IsStarProjection E) (hU : IsSelfAdjoint U) :
    IsSelfAdjoint (crossPart E U) := by
  change star (crossPart E U)=crossPart E U
  simp only [crossPart,star_add,star_sub,star_one,star_mul,
    hE.isSelfAdjoint.star_eq,hU.star_eq,mul_assoc,add_comm]

lemma diagonalPart_norm_le (E U : A) (hE : IsStarProjection E) :
    ‖diagonalPart E U‖≤2*‖U‖ := by
  have hb (P : A) (hP : IsStarProjection P) : ‖P*U*P‖≤‖U‖ := by
    calc
      _≤‖P‖*‖U‖*‖P‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _≤1*‖U‖*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le P hP) (norm_nonneg _))
        (IsStarProjection.norm_le P hP) (norm_nonneg _) (by positivity)
      _=_ := by ring
  exact (norm_add_le _ _).trans ((add_le_add (hb E hE) (hb (1-E) hE.one_sub)).trans_eq (by ring))

end SynchronousBinary.FiniteSpectral
