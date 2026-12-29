import SynchronousBinary.Tsirelson.WeightedGap
import SynchronousBinary.MatrixUltraproductVonNeumann

/-! The variational formulation of the finite-law gap. Both infima below are
real numbers taken over nonempty sets of scores. Compactness of a box of
pair moments supplies the common lower bound. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open Filter MatrixAnalysis
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {n : ℕ}

def FiniteLaw (l : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (p a : Fin d → ℝ),
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ ∀ k : ℕ, l k = ∑ j, p j * (a j)^k

def tracialPairs (L : Fin n → ℕ → ℝ) : Set (Moments (Fin n)) :=
  {m | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 ∧ (∀ x y, τ (x*y) = τ (y*x)) ∧ (∀ x, τ (star x*x) = 0 → x = 0) ∧
    VonNeumannProjection.NormalOnPositive N τ ∧
    (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
    ∃ X : Fin n → N.toStarSubalgebra, (∀ i, IsSelfAdjoint (X i)) ∧
      (∀ i k, (τ ((X i)^k)).re = L i k) ∧ ∀ i j, (τ (X i * X j)).re = m i j}

def limitPairs (L : Fin n → ℕ → ℝ) : Set (Moments (Fin n)) :=
  {m | ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : Fin n → MQ d),
    (∀ i, IsSelfAdjoint (Y i)) ∧ (∀ i k, (utrace d hd ((Y i)^k)).re = L i k) ∧
      ∀ i j, (utrace d hd (Y i * Y j)).re = m i j}

def SameInfima (w : Objective n) : Prop :=
  ∀ L : Fin n → ℕ → ℝ, (tracialPairs L).Nonempty →
    sInf (w '' tracialPairs L) = sInf (w '' limitPairs L)

def FiniteInfimumGap (w : Objective n) : Prop :=
  ∃ L : Fin n → ℕ → ℝ, (∀ i, FiniteLaw (L i)) ∧
    (tracialPairs L).Nonempty ∧ (limitPairs L).Nonempty ∧
    sInf (w '' tracialPairs L) < sInf (w '' limitPairs L)

theorem limit_in_tracial (L : Fin n → ℕ → ℝ) : limitPairs L ⊆ tracialPairs L := by
  rintro m ⟨d,hd,Y,hY,hL,hm⟩
  obtain ⟨N,τ,F,h₁,ht,hf,hno,hF⟩ :=
    exists_normal_matrix_ultraproduct d hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  refine ⟨_,inferInstance,inferInstance,inferInstance,N,τ,h₁,ht,hf,hno,?_,
    fun i => F (Y i),fun i => (hY i).map F,?_,?_⟩
  · intro V hV
    have hp : V * star V * (V * star V) = V * star V := by
      rw [← mul_assoc, mul_assoc V _ V, hV, mul_one]
    have he : 1 - V * star V = 0 := by
      apply hf
      rw [star_sub, star_one, star_mul, star_star, sub_mul, one_mul, mul_sub, mul_one,
        hp, sub_self, sub_zero, map_sub, ht V (star V), hV, sub_self]
    exact (sub_eq_zero.mp he).symm
  · intro i k
    rw [← map_pow, hF]
    exact hL i k
  · intro i j
    rw [← map_mul, hF]
    exact hm i j

theorem cost_bdd (L : Fin n → ℕ → ℝ) (w : Objective n) :
    BddBelow (w '' tracialPairs L) := by
  let R : Moments (Fin n) := fun i j => (L i 2 + L j 2) / 2
  apply ((isCompact_Icc (a := -R) (b := R)).image w.continuous).bddBelow.mono
  apply Set.image_mono
  rintro m ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hfin,X,hX,hL,hm⟩
  have bounds (i j : Fin n) : -R i j ≤ m i j ∧ m i j ≤ R i j := by
    have hp (x : N.toStarSubalgebra) : 0 ≤ (τ (star x*x)).re :=
      (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1
    have ha := hp (X i + X j)
    have hb := hp (X i - X j)
    simp only [star_add, star_sub, (hX i).star_eq, (hX j).star_eq, add_mul, mul_add,
      sub_mul, mul_sub, map_add, map_sub, Complex.add_re, Complex.sub_re, ht (X j) (X i)] at ha hb
    unfold R
    rw [← hL i 2, ← hL j 2, ← hm i j, pow_two, pow_two]
    constructor <;> linarith
  exact ⟨fun i j => (bounds i j).1, fun i j => (bounds i j).2⟩

theorem atoms_finite_law {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (σ : State A) (s : Atoms A) : FiniteLaw (fun k => (σ.val (s.eval^k)).re) := by
  refine ⟨s.n+1, fun j => (σ.val (s.R j)).re, s.loc, ?_, ?_, ?_⟩
  · intro j
    simpa only [(s.proj j).isSelfAdjoint.star_eq, (s.proj j).isIdempotentElem.eq]
      using σ.positive (s.R j)
  · rw [← Complex.re_sum, ← map_sum, s.total, σ.one, Complex.one_re]
  · intro k
    have mulR (j : Fin (s.n+1)) : s.eval * s.R j = (s.loc j:ℂ) • s.R j := by
      unfold Atoms.eval
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · rw [smul_mul_assoc, (s.proj j).isIdempotentElem.eq]
      · intro i _ hij
        rw [smul_mul_assoc, s.orth i j hij, smul_zero]
      · simp
    have powR (j : Fin (s.n+1)) (r : ℕ) :
        s.eval^r * s.R j = ((s.loc j:ℂ)^r) • s.R j := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, mulR, smul_smul, pow_succ]
    have hsum : s.eval^k = ∑ j, ((s.loc j:ℂ)^k) • s.R j := by
      conv_lhs => rw [← mul_one (s.eval^k), ← s.total, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => powR j k)
    simp only [hsum, map_sum, Complex.re_sum, map_smul, smul_eq_mul,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A strict bound against every matrix trial, with a uniform positive margin,
gives strict separation of the two infima for finitely supported laws. -/
theorem strict_infimum_gap {w : Objective n} (h : HasFiniteGap w) : FiniteInfimumGap w := by
  obtain ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hfin,s,ε,hε,hsa,⟨c,d,hd,Y,hY,hl,hc⟩,hg⟩ := h
  let X := fun i => (s i).eval
  let L := fun i (k : ℕ) => (τ ((X i)^k)).re
  let m : Moments (Fin n) := fun i j => (τ (X i * X j)).re
  have hm : m ∈ tracialPairs L :=
    ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hfin,X,hsa,fun _ _ => rfl,fun _ _ => rfl⟩
  let σ : State N.toStarSubalgebra :=
    { val := τ.toLinearMap
      one := h₁
      cyclic := ht
      positive := fun x => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1 }
  have hln : (limitPairs L).Nonempty := ⟨_,d,hd,Y,hY,hl,fun _ _ => rfl⟩
  refine ⟨L, fun i => atoms_finite_law σ (s i), ⟨m,hm⟩, hln, ?_⟩
  apply lt_of_lt_of_le ((csInf_le (cost_bdd L w) (Set.mem_image_of_mem w hm)).trans_lt
    (lt_add_of_pos_right (w m) hε))
  apply le_csInf (hln.image w)
  rintro _ ⟨p,⟨d',hd',Z,hZ,hL,hp⟩,rfl⟩
  rw [← show (fun i j => (utrace d' hd' (Z i * Z j)).re) = p from funext fun i => funext (hp i)]
  exact (hg d' hd' Z hZ hL).le

end SynchronousBinary.Tsirelson.Weighted
