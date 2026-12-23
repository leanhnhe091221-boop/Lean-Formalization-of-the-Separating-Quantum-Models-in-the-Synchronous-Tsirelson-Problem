import SynchronousBinary.Six.Clocks.SixRotationScore
import SynchronousBinary.Shared.Analysis.UnitaryConjugationTaylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! Sharpness of the divided-difference bound on the source side. We conjugate
an actual PVM by an actual unitary; differentiating this curve suffices here,
since the source family is fixed while the perturbation tends to zero. -/
noncomputable section
namespace SynchronousBinary.Six.Rotation
open Filter NormedSpace UnitaryConjugation
open scoped Topology
variable {I A : Type*} [Fintype I] [CStarAlgebra A]

def denominator (a b : I → ℝ) (i j : I) := (a i-a j)*(b i-b j)

omit [Fintype I] in
theorem denominator_swap (a b : I → ℝ) (i j : I) : denominator a b j i=denominator a b i j := by unfold denominator; ring

def generator (F : Resolution I A) (p : A) (v : Moments I) : A :=
  ∑ i,∑ j, v i j • (F.proj i*p*F.proj j)

private theorem generator_skew (F : Resolution I A) (p : A) (hp : IsSelfAdjoint p) (v : Moments I)
    (hv : ∀ i j,v j i = -v i j) : star (generator F p v) = -(generator F p v) := by
  have sa (i) := (F.selfAdjoint i).star_eq
  simp only [generator,star_sum,star_smul,star_trivial,star_mul,sa,hp.star_eq]
  rw [Finset.sum_comm]
  calc (∑ i,∑ j, v j i • (F.proj i*(p*F.proj j))) = ∑ i,∑ j, -(v i j • (F.proj i*p*F.proj j)) := by
         apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
         rw [hv i j,neg_smul,mul_assoc]
       _ = _ := by simp only [Finset.sum_neg_distrib]

private theorem generator_block (F : Resolution I A) (p : A) (v : Moments I) (i j : I) :
    F.proj i*generator F p v*F.proj j = v i j • (F.proj i*p*F.proj j) := by
  classical
  unfold generator
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single j]
    · simp only [mul_smul_comm,smul_mul_assoc]
      congr 1
      calc _ = (F.proj i*F.proj i)*p*(F.proj j*F.proj j) := by simp only [mul_assoc]
           _ = _ := by rw [F.idem,F.idem]
    · intro k _ ne; simp only [mul_smul_comm,smul_mul_assoc,mul_assoc,F.orth k j ne,mul_zero,smul_zero]
    · simp
  · intro k _ ne
    simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,F.orth i k (Ne.symm ne),zero_mul,smul_zero,Finset.sum_const_zero]
  · simp

private def rotate (F : Resolution I A) (K : A) (hK : star K = -K) (s : ℝ) : Resolution I A :=
  let U : unitary A := ⟨exp (s • K), exp_unitary K hK s⟩
  let Φ := Unitary.conjStarAlgAut ℂ A U
  { proj i := Φ (F.proj i)
    idem i := by rw [← map_mul,F.idem]
    orth i j h := by rw [← map_mul,F.orth i j h,map_zero]
    total := by rw [←map_sum,F.total,map_one]
    selfAdjoint i := (F.selfAdjoint i).map Φ }

private theorem rotate_at (F : Resolution I A) (K : A) (hK : star K = -K) (s : ℝ) (i : I) :
    (rotate F K hK s).proj i = orbit K (F.proj i) s := by
  change exp (s • K)*F.proj i*star (exp (s • K)) = _
  rw [star_exp, star_smul, star_trivial, hK]; rfl

/-- A genuine source curve attaining the limiting quotient score in its own
algebra. No bound on the dimension or on the number of spectral values is used. -/
theorem source_rotations [DecidableEq I] (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (ct : Continuous τ)
    (F : Resolution I A) (p : A) (hp : IsStarProjection p) (a b f l r : I → ℝ) (ord : OrderedLists a b)
    (c : Moments I) (sym : ∀ i j,c i j+c j i=2*denominator a b i j) :
    ∃ E : ℝ → Resolution I A,
      Tendsto (fun s => crossCost τ F (E s) p c f s + marginal τ F p l r) (𝓝[>] 0)
        (𝓝 (partitionScore τ F p (quotientWeight a b f) l r)) := by
  let q := denominator a b
  let g (i j) := f i-f j
  let v (i j) := g i j/q i j
  have qs (i j) : q j i=q i j := denominator_swap ..
  have gs (i j) : g j i = -g i j := by unfold g; ring
  have vs (i j) : v j i = -v i j := by simp only [v,gs i j,qs i j,neg_div]
  let K := generator F p v
  have hK := generator_skew F p hp.isSelfAdjoint v vs
  let E := rotate F K hK
  let V (i j) := testBlock F F p i j
  have limE (j) : Tendsto (fun s => (E s).proj j) (𝓝[>] 0) (𝓝 (F.proj j)) := by
    simpa only [E,rotate_at,orbit_zero] using ((orbit_derivative K (F.proj j) 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have limT (i j) : Tendsto (fun s => Tblock F (E s) s i j) (𝓝[>] 0) (𝓝 (v i j • V i j)) := by
    by_cases eq : i=j
    · subst j; simp [Tblock,v,g]
    · have diff := (orbit_derivative K (F.proj j) 0).tendsto_slope_zero_right
      have H := tendsto_const_nhds (x := F.proj i) |>.mul diff
      have ej := F.orth i j eq
      simpa only [Pi.mul_apply,Tblock,if_neg eq,E,rotate_at,zero_add,orbit_zero,mul_smul_comm,
        mul_sub,ej,sub_zero,← mul_assoc,ej,zero_mul,K,generator_block,testBlock,V] using H
  let N (i j) := τ (p*F.proj i*p*F.proj j)
  have ns (i j) : N j i=N i j := by simpa only [N, mul_assoc] using tr (p*F.proj j) (p*F.proj i)
  have lval (i j) : -c i j*τ (star (v i j • V i j)*(v i j • V i j))+2*g i j*τ (star (V i j)*(v i j • V i j)) =
      (-c i j*v i j^2+2*g i j*v i j)*N i j := by
    simp only [V,testBlock,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
      test_gram τ tr _ _ _ (F.isProj _) (F.isProj _) hp.isSelfAdjoint,N]; ring
  have avg : total (fun i j => (-c i j*v i j^2+2*g i j*v i j)*N i j) = total (fun i j => quotientWeight a b f i j*N i j) := by
    apply total_pair
    intro i j; rw [vs i j,gs i j,ns i j]
    change _ = (g i j^2/q i j)*N i j+(g j i^2/q j i)*N i j
    rw [gs i j,qs i j,neg_sq]
    by_cases eq : i=j
    · subst j; simp [v,g]
    · have ne : q i j ≠ 0 := (ord i j eq).ne'
      rw [← add_mul, ← add_mul]
      have rel : c j i = 2*q i j-c i j := by linarith only [sym i j]
      rw [rel]; dsimp [v]; field_simp; ring
  refine ⟨E, ?_⟩
  have ind (i j) : Tendsto (fun s => -c i j*τ (star (Tblock F (E s) s i j)*Tblock F (E s) s i j)+
        2*g i j*τ (star (testBlock F (E s) p i j)*Tblock F (E s) s i j)) (𝓝[>] (0:ℝ))
        (𝓝 ((-c i j*v i j^2+2*g i j*v i j)*N i j)) := by
    rw [← lval]
    have vb : Tendsto (fun s => testBlock F (E s) p i j) (𝓝[>] (0:ℝ)) (𝓝 (V i j)) := tendsto_const_nhds.mul (limE j)
    exact ((ct.continuousAt.tendsto.comp ((limT i j).star.mul (limT i j))).const_mul _).add
      ((ct.continuousAt.tendsto.comp (vb.star.mul (limT i j))).const_mul _)
  have full : Tendsto (fun s => crossCost τ F (E s) p c f s + marginal τ F p l r) (𝓝[>] 0)
      (𝓝 (total (fun i j => (-c i j*v i j^2+2*g i j*v i j)*N i j)+marginal τ F p l r)) :=
    (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ind i j))).add tendsto_const_nhds
  have val : total (fun i j => (-c i j*v i j^2+2*g i j*v i j)*N i j)+marginal τ F p l r =
      partitionScore τ F p (quotientWeight a b f) l r := by rw [avg]; unfold total marginal N partitionScore; ring
  exact val ▸ full

end SynchronousBinary.Six.Rotation
