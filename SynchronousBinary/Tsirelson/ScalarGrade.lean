import SynchronousBinary.Tsirelson.ScalarScore

/-! ## Saturated coisometry rows and energy eigenprojections -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

variable {K : Type*} [Fintype K]

lemma row_orth (R : K → A) (sum : (∑ j, R j * star (R j)) = 1)
    (i : K) (isom : R i * (star (R i) * R i) = R i) (j : K) (ne : i ≠ j) :
    star (R i) * R j = 0 := by
  classical
  let e := (Finset.univ : Finset K).erase i
  have hs : (∑ k ∈ e, R k * star (R k)) = 1 - R i * star (R i) := by
    rw [← sum, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have h : (∑ k ∈ e, star (star (R k) * R i) * (star (R k) * R i)) = 0 := by
    calc
      _ = star (R i) * (∑ k ∈ e, R k * star (R k)) * R i := by
        simp only [Finset.mul_sum,Finset.sum_mul,star_mul,star_star,mul_assoc]
      _ = 0 := by rw [hs,mul_assoc,sub_mul,one_mul,mul_assoc,isom,sub_self,mul_zero]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg _)).mp h
    j (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
  simpa only [star_mul,star_star,star_zero] using
    congrArg star ((CStarRing.star_mul_self_eq_zero_iff _).mp z)

lemma pvm_orth (P : K → A) (proj : ∀ u, IsStarProjection (P u))
    (sum : (∑ u, P u) = 1) {u v : K} (h : u ≠ v) : P u * P v = 0 := by
  have hs : (∑ u, P u * star (P u)) = 1 := by
    simp only [fun u => (proj u).isSelfAdjoint.star_eq,
      fun u => (proj u).isIdempotentElem.eq,sum]
  have hu : P u * (star (P u) * P u) = P u := by
    simp only [(proj u).isSelfAdjoint.star_eq,(proj u).isIdempotentElem.eq]
  simpa only [(proj u).isSelfAdjoint.star_eq] using row_orth P hs u hu v h

variable (P : K → A) (d : K → ℝ)
def energy := ∑ u, d u • P u

lemma energy_left (proj : ∀ u, IsStarProjection (P u)) (sum : (∑ u, P u) = 1) (u) :
    P u * energy P d = d u • P u := by
  classical
  rw [energy,Finset.mul_sum,Finset.sum_eq_single u]
  · rw [mul_smul_comm,(proj u).isIdempotentElem.eq]
  · intro v _ ne
    rw [mul_smul_comm,pvm_orth P proj sum ne.symm,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma energy_sa (proj : ∀ u, IsStarProjection (P u)) : IsSelfAdjoint (energy P d) := by
  change star (∑ u, d u • P u) = _
  simp only [star_sum,star_smul,star_trivial, fun u => (proj u).isSelfAdjoint.star_eq]
  rfl

lemma energy_right (proj : ∀ u, IsStarProjection (P u)) (sum : (∑ u, P u) = 1) (u) :
    energy P d * P u = d u • P u := by
  simpa only [star_mul,(energy_sa P d proj).star_eq,(proj u).isSelfAdjoint.star_eq,star_smul,
    star_trivial] using congrArg star (energy_left P d proj sum u)

def Raises (L : A) (a : ℝ) (x : A) : Prop := L * x = x * L + a • x

lemma Raises.mul {L x y : A} {a b : ℝ} (hx : Raises L a x) (hy : Raises L b y) :
    Raises L (a+b) (x*y) := by
  unfold Raises at *
  rw [← mul_assoc, hx, add_mul, mul_assoc, hy, mul_add, add_smul, mul_smul_comm,
    smul_mul_assoc,mul_assoc]
  abel

lemma raises_walk (S : I → A) (L : A) (h : ∀ i, Raises L (c i) (S i)) (w : List I) :
    Raises L (cost c w) (walk S 1 w) := by
  induction w with
  | nil => simp [Raises, walk]
  | cons i l ih => rw [walk,cost_cons]; exact (h i).mul ih

lemma block_zero (proj : ∀ u, IsStarProjection (P u)) (sum : (∑ u, P u) = 1)
    {x : A} {a : ℝ} (h : Raises (energy P d) a x)
    (u v : K) (ne : d v ≠ d u + a) : P v * x * P u = 0 := by
  have eq : (d v - (d u + a)) • (P v * x * P u) = 0 := by
    have ht := congrArg (fun y => P v * y * P u) h
    change P v * (energy P d * x) * P u = P v * (x * energy P d + a • x) * P u at ht
    rw [← mul_assoc,energy_left P d proj sum,smul_mul_assoc,smul_mul_assoc,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc (P v) (x * energy P d),
      mul_assoc x, energy_right P d proj sum,mul_smul_comm,mul_smul_comm,← mul_assoc] at ht
    rw [sub_smul,add_smul,ht,sub_self]
  exact (smul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)

lemma zero_above (proj : ∀ u, IsStarProjection (P u)) (sum : (∑ u, P u) = 1)
    (lo : ∀ u, 0 ≤ d u) (hi : ∀ v, d v ≤ H)
    {x : A} {a : ℝ} (h : Raises (energy P d) a x) (ha : H < a) : x = 0 := by
  have z (u v) := block_zero P d proj sum h u v (by linarith [lo u,hi v])
  calc
    _ = (∑ v, P v) * x * (∑ u, P u) := by rw [sum,one_mul,mul_one]
    _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum,z,Finset.sum_const_zero]

end SynchronousBinary.Tsirelson.ScalarTrace
