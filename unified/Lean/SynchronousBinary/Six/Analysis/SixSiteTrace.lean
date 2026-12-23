import SynchronousBinary.Six.Analysis.SixEigenspaceCFC
import SynchronousBinary.Shared.Traces.VonNeumannAmplification

/-! Unnormalized site trace of the positive part in the actual Hilbert-space
matrix amplification. A complete family of rectangular columns implements the
formula also for a proper corner; its complementary summand is not counted. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Six.Path
open HilbertMatrix Front Finset
open scoped CStarAlgebra ComplexOrder Classical
variable {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : VonNeumannAlgebra H} {A : Type*} [CStarAlgebra A]

def blocks (W : I → A) (x : A) : Matrix I I A := fun i j=>star (W i)*x*W j
lemma blocks_star (W : I → A) (x : A) : blocks W (star x)=star (blocks W x) := by ext i j; change star (W i)*star x*W j=star (star (W j)*x*W i); simp only [star_mul,star_star,mul_assoc]
lemma blocks_mul (W : I → A) {e : A} (sum : ∑ i,W i*star (W i)=e) (x y : A) : blocks W x*blocks W y=blocks W (x*e*y) := by
  ext i j; rw [Matrix.mul_apply]; change (∑ a,(star (W i)*x*W a)*(star (W a)*y*W j))=star (W i)*(x*e*y)*W j
  rw [←sum]; simp only [mul_sum,sum_mul,mul_assoc]
lemma blocks_zero (W : I → A) : blocks W 0=0 := by ext; simp [blocks]
lemma blocks_sub (W : I → A) (x y : A) : blocks W (x-y)=blocks W x-blocks W y := by ext; simp [blocks,mul_sub,sub_mul]
lemma blocks_sum_trace (τ : A →ₗ[ℝ] ℝ) (tr : ∀ x y,τ (x*y)=τ (y*x)) (W : I → A) {e : A} (sum : ∑ i,W i*star (W i)=e) {x : A} (fix : x*e=x) : τ x=∑ i,τ (blocks W x i i) := by
  calc _ = τ (x*(∑ i,W i*star (W i))) := by rw [sum,fix]
       _ = _ := by rw [mul_sum,map_sum]; apply sum_congr rfl; intro i _; rw [←mul_assoc,tr _ (star (W i)),←mul_assoc]; rfl

def positiveMatrix (N : VonNeumannAlgebra H) (x : Matrix I I N.toStarSubalgebra) : Matrix I I N.toStarSubalgebra :=
  (amplificationEquiv N).symm ((amplificationEquiv N x)⁺)
def positiveScore (τ : N.toStarSubalgebra →ₗ[ℝ] ℝ) (x : Matrix I I N.toStarSubalgebra) := ∑ i,τ (positiveMatrix N x i i)

lemma positive_blocks (W : I → N.toStarSubalgebra) {e : N.toStarSubalgebra} (pe : IsStarProjection e) (sum : ∑ i,W i*star (W i)=e) (x : N.toStarSubalgebra) (sa : IsSelfAdjoint x) (fix : x*e=x) :
    positiveMatrix N (blocks W x)=blocks W x⁺ := by
  let inc := amplificationEquiv (I := I) N
  have P : x⁺*e=x⁺ := posPart_right_fixed pe sa fix
  have Q : x⁻*e=x⁻ := by simpa only [CFC.posPart_neg] using posPart_right_fixed pe sa.neg (by rw [neg_mul,fix])
  have nonneg (z : N.toStarSubalgebra) (h : 0≤z) (f : z*e=z) : 0 ≤ inc (blocks W z) := by
    have l : e*z=z := by simpa only [star_mul,pe.isSelfAdjoint.star_eq,h.isSelfAdjoint.star_eq] using congrArg star f
    let t := CFC.sqrt z
    have et : e*t=t := sqrt_fixed_left e z pe h.isSelfAdjoint l
    have E : star (blocks W t)*blocks W t=blocks W z := by rw [←blocks_star,blocks_mul W sum,mul_assoc,et,show star t=t from (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ h]
    rw [←E,map_mul,map_star]; exact star_mul_self_nonneg _
  have parts : inc (blocks W x)=inc (blocks W x⁺)-inc (blocks W x⁻) := by rw [←map_sub,←blocks_sub,CFC.posPart_sub_negPart _ sa]
  have dis : inc (blocks W x⁺)*inc (blocks W x⁻)=0 := by rw [←map_mul,blocks_mul W sum,P,CFC.posPart_mul_negPart,blocks_zero,map_zero]
  have out := (CFC.posPart_negPart_unique parts dis (nonneg _ (CFC.posPart_nonneg _) P) (nonneg _ (CFC.negPart_nonneg _) Q)).1
  exact inc.symm_apply_eq.mpr out

lemma score_blocks (τ : N.toStarSubalgebra →ₗ[ℝ] ℝ) (tr : ∀ x y,τ (x*y)=τ (y*x)) (W : I → N.toStarSubalgebra) {e : N.toStarSubalgebra} (pe : IsStarProjection e)
    (sum : ∑ i,W i*star (W i)=e) (x : N.toStarSubalgebra) (sa : IsSelfAdjoint x) (fix : x*e=x) : τ x⁺=positiveScore τ (blocks W x) := by
  rw [positiveScore,positive_blocks W pe sum x sa fix]; exact blocks_sum_trace τ tr W sum (posPart_right_fixed pe sa fix)

end SynchronousBinary.Six.Path
