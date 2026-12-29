import SynchronousBinary.Tsirelson.RigidField
import SynchronousBinary.Tsirelson.RigidExceptions
import SynchronousBinary.Tsirelson.ThresholdSites
import SynchronousBinary.Tsirelson.ArithmeticLine

/-! Legal labels and actual diagonal-field parameters for §9.2.
The label selection is fixed while the physical weights converge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter Topology Threshold.Physical
open AppendixA (Matches pad8)
variable {m : ℕ} {p : Weights m} {j : Fin 8 → ℕ}

structure GoodWeights (p : Weights m) : Prop where
  first : p.u = 1
  sign : p.sign = -1
  admissible : Admissible p
  small : p.a < 3
  h_ne : p.h ≠ 0
  g_ne : p.g ≠ 0

lemma Weights.x_inside (p : Weights m) (i : Site m) (hi : i ≠ 0) :
    -p.a < p.x i ∧ p.x i < p.a :=
  abs_lt.mp (p.first.inside i hi).2

lemma Weights.x_zero (p : Weights m) : p.x 0 = p.a := by simp [p.x_site, Word.site]

lemma Weights.x_le (p : Weights m) (i : Site m) : p.x i ≤ p.a := by
  by_cases e : i=0
  · rw [e,p.x_zero]
  exact (p.x_inside i e).2.le

lemma Weights.diag_inj (p : Weights m) (ha : p.a ≤ 3) :
    Function.Injective (fun i => (p.x i)^2 - 100*p.x i) := by
  intro i k he
  have h : p.x i + p.x k - 100 < 0 := by linarith [p.x_le i,p.x_le k]
  apply p.x_injective
  apply sub_eq_zero.mp
  apply Or.resolve_right _ h.ne
  apply mul_eq_zero.mp
  dsimp only at he
  linarith

lemma Weights.diag_pos (p : Weights m) (ha : p.a ≤ 3) (i : Site m) (hi : i ≠ 0) :
    0 < Word.diagonalGap p.a p.b 100 i.val := by
  rw [Word.diagonal_gap,←p.x_site]
  have h := p.x_inside i hi
  exact mul_pos (by linarith) (by linarith)

def position (hj : Legal (dim m) j) (i : Fin 8) : Site m := ⟨j i,hj.lt i⟩

lemma position_ne (hj : Legal (dim m) j) (i : Fin 8) : position (m:=m) hj i ≠ 0 :=
  fun h => (hj.pos i).ne' (congrArg Fin.val h)

def labels (hj : Legal (dim m) j) : Option (Fin 8) → Site m
  | none => 0
  | some i => position hj i

lemma labels_injective (hj : Legal (dim m) j) : Function.Injective (labels hj) := by
  rintro (_|i) (_|k) h
  · rfl
  · exact False.elim (position_ne hj k h.symm)
  · exact False.elim (position_ne hj i h)
  · exact congrArg some (hj.distinct (congrArg Fin.val h))

def diagonalZ (p : Weights m) (j : Fin 8 → ℕ) (i : Fin 8) :=
  Word.diagonalGap p.a p.b 100 (j i)

def diagonalM (p : Weights m) (j : Fin 8 → ℕ) (i : Fin 8) :=
  ∑ k ∈ Finset.range (j i), Word.edge p.a p.b 100 k

def diagonalQ (p : Weights m) (j : Fin 8 → ℕ) (i : Fin 8) :=
  diagonalM p j i / diagonalZ p j i + diagonalM p j 7 / diagonalZ p j 7

lemma diagonalZ_pos (ha : p.a ≤ 3) (hj : Legal (dim m) j) (i : Fin 8) :
    0 < diagonalZ p j i := p.diag_pos ha (position hj i) (position_ne hj i)

lemma diagonalZ_actual (p : Weights m) (hj : Legal (dim m) j) (i : Fin 8) :
    let K := p.field 1 (-100) 0 0 0
    K (position hj i) (position hj i) - K 0 0 = diagonalZ p j i := p.field_difference _

lemma diagonal_ratio (ha : p.a ≤ 3) (hj : Legal (dim m) j) (i : Fin 8) :
    diagonalM p j i / diagonalZ p j i =
      if j i % 2 = 0 then -2 / (100 - p.a - p.x (position hj i))
      else 2 / (p.a - p.x (position hj i)) :=
  Word.diagonal_ratio _ _ _ _ (diagonalZ_pos ha hj i).ne'

theorem diagonal_signed (ha : p.a ≤ 3) (hj : Legal (dim m) j) :
    Word.signedGaps (diagonalQ p j) :=
  Word.diagonal_signed p.a p.b j ha
    (fun i => (p.x_inside _ (position_ne hj i)).1.le)
    (fun i => (p.x_inside _ (position_ne hj i)).2)
    (by rw [hj.odd]; decide) hj.even

lemma weights_y (p : Weights m) (hj : Legal (dim m) j) (had : Admissible p) (i : Fin 8) :
    Word.site p.a p.b (j i) ≠ 0 ∧ p.b - Word.site p.a p.b (j i) ≠ 0 :=
  ⟨p.x_ne_zero (position hj i),p.bx_ne_zero had (position hj i)⟩

theorem selected_variations (p : Weights m) (hj : Legal (dim m) j) (had : Admissible p)
    {i k : Fin 8} (hik : i ≠ k) :
    let l := position hj i
    let r := position hj k
    let x := p.x l
    let y := p.x r
    let Hx := p.H l l
    let Hy := p.H r r
    let Gx := p.G l l
    let Gy := p.G r r
    (Hx-Hy)/(x-y) = -p.h * (1/x) * (1/y) ∧
    (Gx-Gy)/(x-y) - 2 * ((Gx-Gy)/(x-y)) = -p.g * (1/(p.b-x)) * (1/(p.b-y)) ∧
    (2*Hx*Gx-2*Hy*Gy)/(x-y) - 2*(Hx+Hy)*((Gx-Gy)/(x-y)) =
      -(2*p.h*p.g/p.b) * (1/x+1/(p.b-x)) * (1/y+1/(p.b-y)) := by
  have he := p.x_injective.ne (show position hj i ≠ position hj k from
    fun h => hik (hj.distinct (congrArg Fin.val h)))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Word.matched_variations p.b p.h p.g _ _ p.hb.ne'
    (p.x_ne_zero _) (p.x_ne_zero _) (p.bx_ne_zero had _) (p.bx_ne_zero had _) he
  simp only [p.H_diag,p.G_diag had]
  exact ⟨h₁,h₂,h₃.trans h₄⟩

/-- The equal-weight diagonal field in the eight ordered parameters of Appendix A. -/
def center : Fin 8 → ℝ := ![1,1,1,1,-100,0,0,0]

lemma center_weights : AppendixA.weightsOf center = 1 := by
  funext i
  fin_cases i <;> rfl

lemma Matches_b {x : Fin 8 → ℝ} (h : Matches p (pad8 x)) :
    p.b = slope m (AppendixA.weightsOf x) := by
  have he := p.balance
  rw [h.u,h.v,h.w,h.z,h.sign,neg_one_mul,← sub_eq_add_neg] at he
  rw [slope,eq_div_iff (size_pos m).ne',mul_comm]
  exact he

lemma good_of_generic {x : Fin 8 → ℝ} (h : Matches p (pad8 x))
    (hx : AlgebraicIndependent ℚ x) (ha : p.a < 3) (had : Admissible p) : GoodWeights p := by
  have huv : p.u ≠ p.v := by
    rw [h.u,h.v]
    change 1 ≠ x 0
    intro he
    exact hx.transcendental 0 (he ▸ isAlgebraic_one)
  refine ⟨h.u,h.sign,had,ha,?_,?_⟩
  · rw [Weights.h,sq_sub_sq]
    exact mul_ne_zero (add_pos p.hu p.hv).ne' (sub_ne_zero.mpr huv)
  · rw [Weights.g,sq_sub_sq]
    exact mul_ne_zero (add_pos p.hw p.hz).ne' (sub_ne_zero.mpr h.different)

theorem near_center (m : ℕ) :
    ∀ᶠ x in 𝓝 center, ∀ p : Weights m, Matches p (pad8 x) → p.a < 3 := by
  have hx : ∀ᶠ x : Fin 8 → ℝ in 𝓝 center, x 0 < 2 :=
    (continuous_apply 0).continuousAt.eventually_lt continuousAt_const
      (show center 0 < (2:ℝ) by change (1:ℝ)<2; norm_num)
  filter_upwards [hx] with x hx p hp
  rw [Weights.a,hp.u,hp.v]
  change 1+x 0 < 3
  linarith

theorem near_center_signed (m : ℕ) (hj : Legal (dim m) j) :
    ∀ᶠ x in 𝓝 center, ∀ p : Weights m, Matches p (pad8 x) →
      Word.signedGaps (diagonalQ p j) ∧ (∀ i, 0 < diagonalZ p j i) ∧
      Function.Injective (fun i => (p.x i)^2 - 100*p.x i) := by
  filter_upwards [near_center m] with x hx p hp
  have ha := (hx p hp).le
  exact ⟨diagonal_signed ha hj,diagonalZ_pos ha hj,p.diag_inj ha⟩

structure WeightFamily (m : ℕ) where
  params : ℕ → Fin 8 → ℝ
  weights : ℕ → Weights m
  limit : Tendsto params atTop (𝓝 center)
  independent : ∀ k, AlgebraicIndependent ℚ (params k)
  match_params : ∀ k, Matches (weights k) (pad8 (params k))
  good : ∀ k, GoodWeights (weights k)

theorem weight_family (m : ℕ) : Nonempty (WeightFamily m) := by
  obtain ⟨x,hx,h⟩ := exists_seq_forall_of_frequently
    ((AppendixA.frequent_parameters m center center_weights).and_eventually (near_center m))
  choose q hq ha using fun k => (h k).1.2
  exact ⟨⟨x,q,hx,fun k => (h k).1.1,hq,
    fun k => good_of_generic (hq k) (h k).1.1 ((h k).2 _ (hq k)) (ha k)⟩⟩

namespace WeightFamily
variable (f : WeightFamily m)

theorem equal_limit : Tendsto (fun k => AppendixA.weightsOf (f.params k)) atTop (𝓝 1) := by
  rw [← center_weights]
  exact (continuous_pi fun i => continuous_apply (AppendixA.weightIndex i)).continuousAt.tendsto.comp
    f.limit

theorem limit_a : Tendsto (fun k => (f.weights k).a) atTop (𝓝 2) := by
  have he (k) : (f.weights k).a = 1 + AppendixA.weightsOf (f.params k) 0 := by
    rw [Weights.a,(f.match_params k).u,(f.match_params k).v]; rfl
  simp only [he]
  simpa only [Pi.one_apply,one_add_one_eq_two] using!
    (tendsto_pi_nhds.mp f.equal_limit 0).const_add (1:ℝ)

theorem limit_b : Tendsto (fun k => (f.weights k).b) atTop (𝓝 (step m)) := by
  simp only [Matches_b (f.match_params _)]
  have h := ((slope_continuous m).tendsto 1).comp f.equal_limit
  rw [slope_one] at h
  exact h

theorem signs (hj : Legal (dim m) j) (k : ℕ) : Word.signedGaps (diagonalQ (f.weights k) j) :=
  diagonal_signed (f.good k).small.le hj

end WeightFamily
end SynchronousBinary.Tsirelson.Rigid
