import SynchronousBinary.Tsirelson.DualDiagonal
import SynchronousBinary.Tsirelson.EmbeddingAmplification
import SynchronousBinary.MatrixUltraproductVonNeumann

/-! §16.3. Matrix-limit comparison for a fixed Taylor form.
A normalized 5 by 5 amplification realizes an algebraic matrix limit as
an actual C⋆-algebra, so the order and saturation argument applies. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open MatrixAnalysis Topology AppendixB
local notation "U" => (hyperfilter ℕ : Filter ℕ)

def entryEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (f : A ≃⋆ₐ[ℂ] B) :
    Physical A ≃⋆ₐ[ℂ] Physical B :=
  { f.toAlgEquiv.mapMatrix with
    map_smul' := by
      intro c X
      apply Matrix.ext
      intro i j
      exact map_smul f c (X i j)
    map_star' := by
      intro X
      apply Matrix.ext
      intro i j
      exact map_star f (X j i) }

theorem matrix_model (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (V : VonNeumannAlgebra G) (θ : V.toStarSubalgebra →ₚ[ℂ] ℂ)
      (q : V.toStarSubalgebra ≃⋆ₐ[ℂ] Physical (Limit d)),
      θ 1 = 1 ∧ (∀ a b, θ (a*b) = θ (b*a)) ∧ (∀ a, θ (star a*a) = 0 → a = 0) ∧
      Decomposition q.toStarAlgHom θ (targetTrace d hd) := by
  obtain ⟨N,τ,f,hτ,cyc,faith,hn,hf⟩ :=
    exists_normal_matrix_ultraproduct d hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  obtain ⟨G,hG,hI,hC,V,θ,q,hθ,ht,hfaith,_,_,hq⟩ :=
    amplification_model N τ hτ cyc faith hn 5 (by norm_num)
  refine ⟨G,hG,hI,hC,V,θ,q.trans (entryEquiv f.symm),hθ,ht,hfaith,?_⟩
  intro Y
  have h := congrArg Complex.re (hq Y)
  norm_num [Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Complex.re (by
    change τ (q Y i i) = matrixUltratrace d hd (hyperfilter ℕ) (f.symm (q Y i i))
    rw [← hf, f.apply_symm_apply])

variable (p : Rank)

theorem upper_projection {B : Type*} [Ring B] [StarRing B] (j : Fin 4) :
    IsStarProjection (upper (B := B) p j) := by
  constructor
  · change upper p j * upper p j = upper (B := B) p j
    rw [upper, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    split <;> simp
  · unfold IsSelfAdjoint
    ext i k
    by_cases h : i = k
    · subst k
      simp [upper, Matrix.star_apply, apply_ite star]
    · simp [upper, Matrix.star_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (Z : Ix → A) (κ : Ix → ℝ) (F : EntryForm)

def prescribed (k : ℕ) := ∑ i, (τ (blocks p Z i ^ k)).re

def initial := energy p κ (fun i => (τ (blocks p Z i)).re) / 5

def second := curvature F τ (Matrix.diagonal (blocks p Z))

def diagonalForm (F : EntryForm) : Coeff := fun i j => F (i,i) (j,j)

omit [StarOrderedRing A] in
theorem second_eq : 5 * second p τ Z F = trScore τ (diagonalForm F) (blocks p Z) :=
  amplified_diagonal F τ.toLinearMap (blocks p Z)

theorem ordered (hτ : τ 1 = 1) (hz : ∀ i, IsSelfAdjoint (Z i)) (hκ : StrictMono κ)
    {x y : ℝ} (h : Realized p κ F (prescribed p τ Z) x y) :
    initial p τ Z κ ≤ x ∧ (x = initial p τ Z κ →
      ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (W : Ix → Limit d),
        Matches τ Z d hd W ∧ (∑ i, W i) = 0 ∧
        5*y = trScore (targetTrace d hd) (diagonalForm F)
          (clusterShift (center p) (width Z) W)) := by
  obtain ⟨d,hd,Y,hy,hs,hl,rfl,rfl⟩ := h
  obtain ⟨G,hG,hI,hC,V,θ,q,hθ,cyc,faith,ht⟩ := matrix_model d hd
  let X := q.symm Y
  have hx : IsSelfAdjoint X := hy.map q.symm
  have hq : q.toStarAlgHom X = Y := q.apply_symm_apply _
  have hm : Mixture τ θ (blocks p Z) X := by
    intro k
    rw [ht, map_pow, hq]
    exact hl k
  let Q (j : Fin 4) := q.symm (upper p j)
  have hp (j) : IsStarProjection (Q j) := (upper_projection p j).map q.symm
  have hv := decode τ θ p κ d hd q.toStarAlgHom Q (fun j => q.apply_symm_apply _)
    hp hτ hθ cyc faith ht hκ hz hx hm (by rw [hq]; exact hs)
  dsimp only at hv
  rw [hq] at hv
  constructor
  · exact div_le_div_of_nonneg_right hv.1 (by norm_num)
  · intro he
    obtain ⟨W,hw,hw0,heq⟩ := hv.2 ((div_left_inj' (by norm_num : (5:ℝ) ≠ 0)).mp he)
    refine ⟨d,hd,W,hw,hw0,?_⟩
    rw [heq]
    exact amplified_diagonal F (targetTrace d hd) _

/-- Trial inequality (16.1) after cancelling the common constant and
dividing by t. The physical matrices still carry all off-diagonal entries. -/
def Trials : Prop :=
  ∃ (R C : ℝ) (t : ℕ → ℝ), 0 ≤ R ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ n, ∃ x y, BoundedPair p κ F (prescribed p τ Z) R x y ∧
      x + t n * y / 2 ≤ initial p τ Z κ + t n * second p τ Z F / 2 + C * (t n)^2

theorem comparison (hτ : τ 1 = 1) (hz : ∀ i, IsSelfAdjoint (Z i)) (hκ : StrictMono κ)
    (trials : Trials p τ Z κ F) : ClusterComparison τ (diagonalForm F) Z := by
  obtain ⟨R,C,t,hR,ht,ht₀,htr⟩ := trials
  choose x y hxy hle using htr
  let a := initial p τ Z κ
  let b := second p τ Z F
  have hx (n) : a ≤ x n := by
    obtain ⟨d,hd,Y,hy,hs,hl,hx,hy',_⟩ := hxy n
    exact (ordered p τ Z κ F hτ hz hκ (x := x n) (y := y n)
      ⟨d,hd,Y,hy,hs,hl,hx,hy'⟩).1
  obtain ⟨u,v,huv,hu,hv⟩ := diagonal_pair p κ F (prescribed p τ Z) R hR hxy
  have ht' := ht₀.mono_left Nat.hyperfilter_le_atTop
  have hor := ordered p τ Z κ F hτ hz hκ huv
  have hu' : u = a := by
    have hh := le_of_tendsto_of_tendsto' (hu.add ((ht'.mul hv).div_const 2))
      (((tendsto_const_nhds (x := a)).add ((ht'.mul_const b).div_const 2)).add
        ((ht'.pow 2).const_mul C)) hle
    exact le_antisymm (by simpa using hh) hor.1
  have hv' : v ≤ b := by
    have hl (n) : y n ≤ b + 2*C*t n := by
      apply le_of_mul_le_mul_left _ (ht n)
      have hle' : x n + t n * y n / 2 ≤ a + t n * b / 2 + C * (t n)^2 := hle n
      linarith only [hx n,hle']
    simpa using le_of_tendsto_of_tendsto' hv ((ht'.const_mul (2*C)).const_add b) hl
  obtain ⟨d,hd,W,hw,hs,hscore⟩ := hor.2 hu'
  refine ⟨{(a,v)},a,b,0,t,center p,width Z,isCompact_singleton,?_,ht,ht₀,width_pos Z,?_,?_⟩
  · rintro _ rfl
    exact le_rfl
  · intro n
    refine ⟨(a,v),rfl,?_⟩
    dsimp
    linarith only [mul_le_mul_of_nonneg_left hv' (ht n).le]
  · rintro _ rfl _
    refine ⟨d,hd,W,hw,hs,?_⟩
    exact (mul_sub (5:ℝ) v b).trans (congrArg₂ (· - ·) hscore (second_eq p τ Z F))

end SynchronousBinary.Tsirelson.Dual.Clusters
