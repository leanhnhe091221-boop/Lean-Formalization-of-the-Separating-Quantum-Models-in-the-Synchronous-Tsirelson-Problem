import SynchronousBinary.Six.Geometry.SixAtlasWindowEstimate

/-! Exact additivity of the path positive-part trace under cutting at a
zero retained space. The surviving intervals need not exhaust all sites;
the complement contributes the zero operator. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real
open scoped Real CStarAlgebra ComplexOrder Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {X : Type} [Fintype X] [DecidableEq X] {K : Type} [Fintype K]

lemma posPart_orth_sum (τ : K→Block X A) (sa : ∀ k,IsSelfAdjoint (τ k))
    (orth : ∀ k l,k≠l → ∀ i j : Bool, (if i then (τ k)⁺ else (τ k)⁻)*(if j then (τ l)⁺ else (τ l)⁻)=0) :
    (∑ k,τ k)⁺=∑ k,(τ k)⁺ := by
  have eq : ∑ k,τ k=(∑ k,(τ k)⁺)-∑ k,(τ k)⁻ := by rw [←sum_sub_distrib]; exact sum_congr rfl (fun k _=>(CFC.posPart_sub_negPart _ (sa k)).symm)
  have dis : (∑ k,(τ k)⁺)*(∑ k,(τ k)⁻)=0 := by
    rw [sum_mul]; apply sum_eq_zero; intro i _; rw [mul_sum]; apply sum_eq_zero; intro j _; by_cases e : i=j
    · subst j; exact CFC.posPart_mul_negPart _
    · exact orth i j e true false
  exact (CFC.posPart_negPart_unique eq dis (sum_nonneg (fun _ _=>CFC.posPart_nonneg _)) (sum_nonneg (fun _ _=>CFC.negPart_nonneg _))).1

/-- Trace of a sum of rectangular, mutually orthogonal embeddings. The
matrices at the different interval lengths are not put into a common size. -/
theorem chart_sum_trace {J : K→Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)] (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a))
    (V : ∀ k,Matrix X (J k) A) (iso : ∀ k,(V k)ᴴ*V k=1) (disj : ∀ k l,k≠l → (V k)ᴴ*V l=0) (H : ∀ k,Block (J k) A) (sa : ∀ k,IsSelfAdjoint (H k)) :
    amp τ X (∑ k,(rectFold (V k) (iso k)).embed (H k))⁺=∑ k,amp τ (J k) (H k)⁺ := by
  let φ := fun k=>(rectFold (V k) (iso k)).embed
  have dis (k l) (h : k≠l) (a : Block (J k) A) (b : Block (J l) A) : φ k a*φ l b=0 := by
    change block ((V k*entries a*(V k)ᴴ)*(V l*entries b*(V l)ᴴ))=block 0; simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc (V k)ᴴ (V l),disj k l h,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]
  have pos (k) : (φ k (H k))⁺=φ k (H k)⁺ := (pos_natural _ _ (sa k)).symm
  have neg (k) : (φ k (H k))⁻=φ k (H k)⁻ := by rw [←CFC.posPart_neg,←map_neg,←CFC.posPart_neg]; exact (pos_natural _ _ (sa k).neg).symm
  rw [posPart_orth_sum (fun k=>φ k (H k)) (fun k=>(sa k).map (φ k)) (fun k l ne i j=>by cases i <;> cases j <;> simpa only [if_true,if_false,Bool.false_eq_true,pos,neg] using dis k l ne _ _),map_sum]
  apply sum_congr rfl; intro k _; rw [pos]; exact rect_trace τ cyc (V k) (iso k) _

/-- `insertion σ` identifies an interval with the specified physical sites. -/
def insertion {J : Type} (σ : J→X) : Matrix X J A := fun i j=>if σ j=i then 1 else 0
private lemma overlap_id {i j : X} : (∑ t : X,star (if i=t then (1:A) else 0)*(if j=t then 1 else 0))=if i=j then 1 else 0 := by
  rw [sum_eq_single i]
  · by_cases h : i=j <;> simp [h,eq_comm]
  · intro k _ ne; simp [Ne.symm ne]
  · simp
lemma insertion_iso {J : Type} [Fintype J] [DecidableEq J] (σ : J→X) (inj : Function.Injective σ) : (insertion (A:=A) σ)ᴴ*insertion (A:=A) σ=1 := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; change (∑ k : X,star (if σ i=k then (1:A) else 0)*(if σ j=k then 1 else 0))=_; rw [overlap_id,Matrix.one_apply]; simp only [inj.eq_iff]
lemma insertion_disjoint {I J : Type} (σ : I→X) (δ : J→X) (dis : ∀ i j,σ i≠δ j) : (insertion (A:=A) σ)ᴴ*insertion (A:=A) δ=0 := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; change (∑ k : X,star (if σ i=k then (1:A) else 0)*(if δ j=k then 1 else 0))=0; rw [overlap_id,if_neg (dis i j)]

end SynchronousBinary.Six.Path.BlockTrace
