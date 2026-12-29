import SynchronousBinary.Tsirelson.EmbeddingSpectral
import SynchronousBinary.Tsirelson.EmbeddingCorners

/-! §17. A single choice of pairings lifts off-diagonal partial
isometries on all three sides of a triangle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis Corners
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace SpectralTest
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]

def shift (p q x : A) := (Real.sqrt 2 / 2) • (x + (p-q))
def edge {Γ : Type*} (p q : A) (X : Γ → A) := Set.range X ∪ Set.range (fun u => shift p q (X u))

variable {S : Set A} {τ : A →ₗ[ℝ] ℝ} {θ : B →ₗ[ℝ] ℝ}
variable {p q a : A} {P Q : B}

theorem Match.lift_arrow (M : Match S τ θ)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (ho : p*q = 0) (ha : Arrow p q a)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hpm : (p,P) ∈ M.R) (hqm : (q,Q) ∈ M.R) (hx : a + star a ∈ S)
    (hw : shift p q (a + star a) ∈ S) :
    ∃ v : B, Arrow P Q v ∧ (a + star a, v + star v) ∈ M.R := by
  let T := a + star a
  have hs : star T = T := by unfold T; rw [star_add,star_star,add_comm]
  have ho' := ha.reverseOrthogonal ho
  have ha2 := ha.vanishLeft (ha.vanishRight ho')
  have hb2 := ha.adjoint.vanishLeft (ha.adjoint.vanishRight ho)
  have hT : T*T=p+q := by
    unfold T
    rw [add_mul,mul_add,mul_add,ha2,hb2,ha.initial,ha.range,zero_add,add_zero]
  have hl : (p+q)*T=T := by
    simp only [T,add_mul,mul_add,ha.left,ha.adjoint.left,ha.vanishLeft ho',
      ha.adjoint.vanishLeft ho,add_zero,zero_add]
  have hl' : (p+q)*(p-q)=p-q := by
    rw [add_mul,mul_sub,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,ho,ho']
    abel
  have hts : shift p q T * shift p q T = p+q := by
    have he : (T+(p-q))*(T+(p-q)) = (p+q)+(p+q) := by
      have hd : (p-q)*(p-q)=p+q := by
        rw [sub_mul,mul_sub,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,ho,ho']
        abel
      rw [add_mul,mul_add,mul_add (p-q),hT,hd]
      simp only [T,sub_mul,mul_sub,mul_add,add_mul,ha.left,ha.right,ha.adjoint.left,
        ha.adjoint.right,ha.vanishLeft ho',ha.vanishRight ho',ha.adjoint.vanishLeft ho,
        ha.adjoint.vanishRight ho]
      abel
    unfold shift
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,he, ←two_smul ℝ,smul_smul,
      show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) * 2 = 1 by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)], one_smul]
  have ht3 : T*T*T=T := by rw [hT,hl]
  have hw3 : shift p q T * shift p q T * shift p q T = shift p q T := by
    rw [hts]
    unfold shift
    rw [mul_smul_comm,mul_add,hl,hl']
  have hwsa : star (shift p q T) = shift p q T := by
    unfold shift
    rw [star_smul,star_trivial,star_add,star_sub,hs,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]
  obtain ⟨y,hy,hys,hy2,hy3⟩ := M.cubic hx hs ht3
  obtain ⟨z,hz,_,hz2,_⟩ := M.cubic hw hwsa hw3
  change (T*T,_) ∈ M.R at hy2
  change (shift p q T * shift p q T,_) ∈ M.R at hz2
  rw [hT] at hy2
  rw [hts] at hz2
  have hadd : (p+q,P+Q) ∈ M.R := M.R.add_mem hpm hqm
  have hy' := M.unique hy2 hadd
  have hz' := M.unique hz2 hadd
  have hshift : (shift p q T,shift P Q y) ∈ M.R :=
    M.R.smul_mem _ (M.R.add_mem hy (M.R.sub_mem hpm hqm))
  have hv := M.unique hz hshift
  rw [hv] at hz'
  have he : (y+(P-Q))*(y+(P-Q))=(P+Q)+(P+Q) := by
    have h := congrArg (fun b : B => (2:ℝ) • b) hz'
    unfold shift at h
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul] at h
    rw [show (2:ℝ)*(Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) = 1 by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)],one_smul,two_smul] at h
    exact h
  have hyl : (P+Q)*y=y := by rw [← hy']; exact hy3
  have hyr : y*(P+Q)=y := by rw [← hy',← mul_assoc]; exact hy3
  obtain ⟨har,heq⟩ := from_squares hP hQ (M.orthog hpm hqm hP hQ ho) hys hyl hyr hy' he
  exact ⟨P*y*Q,har,by rw [← heq]; exact hy⟩

end SpectralTest
end SynchronousBinary.Tsirelson
