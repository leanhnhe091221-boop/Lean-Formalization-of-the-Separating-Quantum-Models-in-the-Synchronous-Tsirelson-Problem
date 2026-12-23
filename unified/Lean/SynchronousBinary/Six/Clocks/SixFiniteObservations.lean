import SynchronousBinary.Six.Analysis.SixDividedTangent
import SynchronousBinary.Six.Clocks.SixCountableRows

/-! A finite list of resolvent-square equalities and positive-part lower bounds
is fitted by one point of the actual matrix moment closure. Additional projections
serve as testers. Treating the paired data as linear functions of a moment table
avoids any compactness assumption on operators of a fixed matrix dimension. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Set
open scoped ComplexOrder

structure TangentTest where
  site : ℝ
  lam : ℝ
  mu : ℝ
  bias : ℝ

variable {I J K : Type*} [Fintype I]

def curveSquare (x t : I → ℝ) (s : ℝ) (m : Moments (I ⊕ J)) : ℝ :=
  ∑ i, ∑ j, t i*resCoeff s (x i)*(t j*resCoeff s (x j))*m (.inl i) (.inl j)

def testerValue (x t : I → ℝ) (T : TangentTest) (j : J) (m : Moments (I ⊕ J)) : ℝ :=
  T.bias*m (.inr j) (.inr j) + ∑ i, t i*tangentCoeff T.site T.lam T.mu (x i) *
    ((m (.inr j) (.inl i) + m (.inl i) (.inr j))/2)

def observations (x t : I → ℝ) (s : K → ℝ) (T : J → TangentTest) :
    Moments (I ⊕ J) →ₗ[ℝ] DataVec (I ⊕ K) J where
  toFun m := (Sum.elim (fun i => m (.inl i) (.inl i)) (fun k => curveSquare x t (s k) m),
    fun j => testerValue x t (T j) j m)
  map_add' m n := by
    apply Prod.ext
    · funext i; cases i with
      | inl i => rfl
      | inr k => simp [curveSquare, mul_add, Finset.sum_add_distrib]
    · funext j; simp only [testerValue, Pi.add_apply, Prod.snd_add]
      simp_rw [show ∀ a b c d e : ℝ, e*((a+b+(c+d))/2) = e*((a+c)/2)+e*((b+d)/2) by intros; ring,
        Finset.sum_add_distrib, mul_add]
      ring
  map_smul' u m := by
    apply Prod.ext
    · funext i; cases i with
      | inl i => rfl
      | inr k =>
        simp only [curveSquare, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Prod.smul_fst, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    · funext j; simp only [testerValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd,
        Finset.mul_sum, mul_add]; congr 1
      · ring
      · apply Finset.sum_congr rfl; intro i _; ring

private lemma swapThree {L N O : Type*} [Fintype L] [Fintype N] [Fintype O] (f : L → N → O → ℝ) :
    (∑ i,∑ j,∑ k, f i j k) = ∑ k,∑ i,∑ j, f i j k := by
  calc _ = ∑ i,∑ k,∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
       _ = _ := Finset.sum_comm

private lemma split_diagonal [DecidableEq I] (b n : I → I → ℝ) :
    (∑ i,∑ j, (if i=j then 0 else b i j)*n i j) + (∑ i, b i i*n i i) = ∑ i,∑ j,b i j*n i j := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have diag : (∑ j, if i=j then b i j*n i j else 0) = b i i*n i i := by simp
  rw [← diag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

private theorem square_expansion [Fintype K] (x t : I → ℝ) (s d : K → ℝ) (m : Moments (I ⊕ J)) :
    (∑ i,∑ j,t i*t j*oldPair s d (x i) (x j)*m (.inl i) (.inl j)) = ∑ k,d k*curveSquare x t (s k) m := by
  simp only [oldPair, curveSquare, Finset.mul_sum, Finset.sum_mul]
  rw [swapThree]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem cross_expansion [Fintype J] (x t : I → ℝ) (T : J → TangentTest) (w : J → ℝ) (m : Moments (I ⊕ J)) :
    (∑ i,∑ j, 1/2*w j*t i*tangentCoeff (T j).site (T j).lam (T j).mu (x i)*m (.inl i) (.inr j)) +
    (∑ j,∑ i, 1/2*w j*t i*tangentCoeff (T j).site (T j).lam (T j).mu (x i)*m (.inr j) (.inl i)) +
    (∑ j,w j*(T j).bias*m (.inr j) (.inr j)) = ∑ j,w j*testerValue x t (T j) j m := by
  rw [Finset.sum_comm (f := fun (i : I) (j : J) => _), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [testerValue, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, add_comm]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro i _; ring

theorem tangent_score [Fintype J] [Fintype K] [DecidableEq I]
    (x t a : I → ℝ) (T : J → TangentTest) (w : J → ℝ) (s d : K → ℝ) (m : Moments (I ⊕ J)) :
    score (tangentWeights x t a (fun j => (T j).site) (fun j => (T j).lam) (fun j => (T j).mu) w (fun j => (T j).bias) s d) m =
      (∑ i, a i*m (.inl i) (.inl i)) + (∑ k, d k*curveSquare x t (s k) m) + ∑ j, w j*testerValue x t (T j) j m := by
  have diag := split_diagonal (fun i j => t i*t j*oldPair s d (x i) (x j)) (fun i j => m (.inl i) (.inl j))
  simp only [score, Fintype.sum_sum_type, tangentWeights, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib, sq]
  rw [← square_expansion, ← cross_expansion, ← diag]
  abel

/-- Simultaneous comparison, with test-row projectors in the very same moment
matrix. Original site repetitions (including many terms at one pole) are allowed. -/
theorem FamilyComparison.finite_observations {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (h : FamilyComparison) (M : FiniteModel) (P : I ⊕ J → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t : I → ℝ) (T : J → TangentTest) (s : K → ℝ)
    (ht : ∀ i, 0 < t i) (hm : ∀ j, (T j).mu ≤ 0) (hz : ∀ j i, (T j).site ≠ x i) (hs : ∀ k i, s k ≠ x i) :
    let src := fun i j => (M.trace (P i*P j)).re
    ∃ q : Moments (I ⊕ J), MatrixApproximable q ∧
      (observations x t s T q).1 = (observations x t s T src).1 ∧
      ∀ j, testerValue x t (T j) j src ≤ testerValue x t (T j) j q := by
  classical
  let src := fun i j => (M.trace (P i*P j)).re
  let F := observations x t s T
  let C := {q : Moments (I ⊕ J) | MatrixApproximable q}
  have cont : Continuous F := F.continuous_of_finiteDimensional
  have ne : C.Nonempty := by rw [show C = matrixHull (I ⊕ J) from matrixApproximable_set_eq_closure]; exact matrixHull_nonempty _
  obtain ⟨_, ⟨q, hq, rfl⟩, heq, htest⟩ := simultaneous_domination (K := F '' C)
    (matrixApproximable_isCompact.image cont) (matrixApproximable_convex.linear_image F) (ne.image F)
    (F src).1 (F src).2 (fun a w hw b H => by
      obtain ⟨q, hq, win⟩ := h.tangent_dom M P hp x t (fun i => a (.inl i)) _ _ _ w _ s (fun k => a (.inr k)) ht hm hw hz hs
      change score _ src ≤ score _ q at win
      rw [tangent_score (T := T), tangent_score (T := T)] at win
      have expand (n : Moments (I ⊕ J)) : (∑ i, a i*(F n).1 i) =
          (∑ i, a (.inl i)*n (.inl i) (.inl i)) + ∑ k, a (.inr k)*curveSquare x t (s k) n := by
        simp only [F, observations, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [expand] at H
      exact ⟨F q, ⟨q, hq, rfl⟩, by rw [expand]; exact H.trans_le win⟩)
  exact ⟨q, hq, heq, htest⟩

end SynchronousBinary.Six
