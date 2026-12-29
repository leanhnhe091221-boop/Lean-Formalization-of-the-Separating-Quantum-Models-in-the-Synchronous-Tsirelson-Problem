import SynchronousBinary.Tsirelson.RigidChain
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Star.StarProjection

/-! Real representations in both families of Lemma 7.1, with scalar complex
commutant. The second family gives the four projections used in Lemma 7.3. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Filter Topology

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Site n) (Site n) ℝ

def complexify (A : Mat n) : Matrix (Site n) (Site n) ℂ := A.map Complex.ofReal

lemma commute_diagonal {X : Matrix (Site n) (Site n) ℂ}
    {x : Site n → ℝ} (hx : Function.Injective x)
    (hc : Commute X (complexify (diagonal x))) : X = diagonal (fun i => X i i) := by
  have he : complexify (diagonal x) = diagonal (fun i => (x i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [complexify,h]
  rw [he] at hc
  ext i j
  by_cases h : i = j
  · simp [h]
  rw [Matrix.diagonal_apply,if_neg h]
  have hij := congrArg (fun M : Matrix (Site n) (Site n) ℂ => M i j) hc.eq
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hij
  have hne : (x j:ℂ) ≠ x i := fun e => h (hx (Complex.ofReal_injective e.symm))
  exact (mul_eq_zero.mp (show X i j * ((x j:ℂ) - x i) = 0 by
    rw [mul_sub,hij,mul_comm,sub_self])).resolve_right (sub_ne_zero.mpr hne)

lemma agree_edge {d : Site n → ℂ} {A : Mat n}
    (hc : Commute (diagonal d) (complexify A))
    {i j : Site n} (h : 0 < A i j) : d i = d j := by
  have hij := congrArg (fun M : Matrix (Site n) (Site n) ℂ => M i j) hc.eq
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] at hij
  exact mul_left_cancel₀ (show complexify A i j ≠ 0 from Complex.ofReal_ne_zero.mpr h.ne') hij

def ScalarCommutant (A B C D : Mat n) : Prop :=
  ∀ X : Matrix (Site n) (Site n) ℂ,
    Commute X (complexify A) → Commute X (complexify B) →
    Commute X (complexify C) → Commute X (complexify D) →
    ∃ c : ℂ, X = c • 1

theorem Weights.scalar_commutant (p : Weights n) :
    ScalarCommutant p.first.S p.first.T p.second.S p.second.T := by
  intro X hS hT hU _
  have hadd : p.u • complexify p.first.S + p.v • complexify p.first.T =
      complexify (diagonal p.x) := by
    have he : p.u • p.first.S + p.v • p.first.T = diagonal p.x := p.first.sum_eq
    rw [← he]
    ext i j
    simp [complexify,Complex.real_smul]
  have hc := (hS.smul_right p.u).add_right (hT.smul_right p.v)
  rw [hadd] at hc
  have hx := commute_diagonal p.x_injective hc
  have ha : Commute (diagonal (fun i => X i i)) (complexify p.first.S) := hx ▸ hS
  have hb : Commute (diagonal (fun i => X i i)) (complexify p.second.S) := hx ▸ hU
  have hall : ∀ i, X i i = X 0 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j hj =>
      rcases p.connected j with h | h
      · exact (agree_edge ha h).symm.trans hj
      · exact (agree_edge hb h).symm.trans hj
  refine ⟨X 0 0,hx.trans ?_⟩
  ext i j
  by_cases h : i = j <;> simp [h,hall]

def Symmetry (A : Mat n) : Prop := IsSelfAdjoint A ∧ A * A = 1

def HasBlock (n : ℕ) (u v w z b sign : ℝ) : Prop :=
  ∃ A B C D : Mat n,
    Symmetry A ∧ Symmetry B ∧ Symmetry C ∧ Symmetry D ∧
    (u • A + v • B) + (w • C + z • D) = b • (1 : Mat n) ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = 1 ∧ D.trace = sign ∧
    ScalarCommutant A B C D

theorem Weights.hasBlock (p : Weights n) :
    HasBlock n p.u p.v p.w p.z p.b p.sign :=
  ⟨p.first.S,p.first.T,p.second.S,p.second.T,
    ⟨p.first.S_selfAdjoint,p.first.S_sq⟩,⟨p.first.T_selfAdjoint,p.first.T_sq⟩,
    ⟨p.second.S_selfAdjoint,p.second.S_sq⟩,⟨p.second.T_selfAdjoint,p.second.T_sq⟩,
    p.block_sum,p.block_traces.1,p.block_traces.2.1,p.block_traces.2.2.1,
    p.block_traces.2.2.2,p.scalar_commutant⟩

def size (n : ℕ) : ℝ := ((2*n+1:ℕ) : ℝ)

lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

lemma equal_interior (n : ℕ) (b : ℝ) (hb : 0 < b)
    (he : size n * b = 2 ∨ size n * b = 4) : Interior 1 1 1 1 b n := by
  intro k hk ht
  have hlt : (k:ℝ) < size n := by unfold size; exact_mod_cast (show k < 2*n+1 by omega)
  have h₁ := mul_lt_mul_of_pos_right hlt hb
  have h₂ : 0 < (k:ℝ)*b := by positivity
  have hn : (1:ℝ)+1-k*b ≠ 0 := by
    intro e
    cases he with
    | inl h => linarith
    | inr h =>
      have hs : size n = 2*(k:ℝ) := mul_right_cancel₀ hb.ne' (by linarith)
      unfold size at hs
      have : 2*n+1 = 2*k := by exact_mod_cast hs
      omega
  have ht' : |(1:ℝ)+1-k*b| < 1+1 := by
    rw [abs_lt]; rcases he with h | h <;> constructor <;> linarith
  split <;> exact ⟨by rw [sub_self,abs_zero]; exact abs_pos.mpr hn,ht'⟩

def caseII (n : ℕ) : Weights n where
  u := 1
  v := 1
  w := 1
  z := 1
  b := 4 / size n
  sign := 1
  hu := by norm_num
  hv := by norm_num
  hw := by norm_num
  hz := by norm_num
  hb := div_pos (by norm_num) (size_pos n)
  unit_sign := by norm_num
  balance := by
    change size n * (4/size n) = _
    rw [mul_div_cancel₀ _ (size_pos n).ne']
    norm_num
  inside := equal_interior n _ (div_pos (by norm_num) (size_pos n))
    (Or.inr (mul_div_cancel₀ _ (size_pos n).ne'))

theorem equal_block (n : ℕ) : HasBlock n 1 1 1 1 (4/size n) 1 :=
  (caseII n).hasBlock

abbrev Params := Fin 3 → ℝ
def slope (n : ℕ) (t : Params) : ℝ := (1+t 0+t 1-t 2)/size n

lemma slope_one (n : ℕ) : slope n 1 = 2/size n := by
  simp only [slope,Pi.one_apply]; ring

lemma slope_continuous (n : ℕ) : Continuous (slope n) := by
  unfold slope
  fun_prop

theorem nearby_interior (n : ℕ) :
    ∀ᶠ t : Params in 𝓝 1, Interior 1 (t 0) (t 1) (t 2) (slope n t) n := by
  have hbase : Interior 1 1 1 1 (slope n 1) n := by
    rw [slope_one]
    exact equal_interior n _ (div_pos (by norm_num) (size_pos n))
      (Or.inl (mul_div_cancel₀ _ (size_pos n).ne'))
  have hall : ∀ᶠ t : Params in 𝓝 1, ∀ k ∈ Finset.Icc 1 (2*n),
      if k % 2 = 0 then |1-t 0| < |1+t 0-k*slope n t| ∧ |1+t 0-k*slope n t| < 1+t 0
      else |t 1-t 2| < |1+t 0-k*slope n t| ∧ |1+t 0-k*slope n t| < t 1+t 2 := by
    apply (Filter.eventually_all_finset _).mpr
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    have hb := hbase k h₁ h₂
    have hs := slope_continuous n
    have hx : ContinuousAt (fun t : Params => |1+t 0-k*slope n t|) 1 := by fun_prop
    by_cases he : k % 2 = 0
    · rw [if_pos he] at hb
      simp only [he,if_true]
      have ha : ContinuousAt (fun t : Params => |1-t 0|) 1 :=
        (continuousAt_const.sub (continuous_apply 0).continuousAt).abs
      have hc : ContinuousAt (fun t : Params => 1+t 0) 1 :=
        continuousAt_const.add (continuous_apply 0).continuousAt
      exact (ha.eventually_lt hx hb.1).and (hx.eventually_lt hc hb.2)
    · rw [if_neg he] at hb
      simp only [he,if_false]
      have ha : ContinuousAt (fun t : Params => |t 1-t 2|) 1 := by fun_prop
      have hc : ContinuousAt (fun t : Params => t 1+t 2) 1 := by fun_prop
      exact (ha.eventually_lt hx hb.1).and (hx.eventually_lt hc hb.2)
  exact hall.mono fun _ h k hk ht => h k (Finset.mem_Icc.mpr ⟨hk,ht⟩)

theorem nearby_block (n : ℕ) :
    ∀ᶠ t : Params in 𝓝 1, HasBlock n 1 (t 0) (t 1) (t 2) (slope n t) (-1) := by
  have hp : ∀ᶠ t : Params in 𝓝 1, ∀ i, 0 < t i := by
    apply Filter.eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by simp)
  have hb : ∀ᶠ t : Params in 𝓝 1, 0 < slope n t := by
    apply continuousAt_const.eventually_lt (slope_continuous n).continuousAt
    rw [slope_one]
    exact div_pos (by norm_num) (size_pos n)
  filter_upwards [hp,hb,nearby_interior n] with t ht h₁ h₂
  have he : size n * slope n t = 1+t 0+t 1+(-1)*t 2 := by
    rw [slope,mul_div_cancel₀ _ (size_pos n).ne']; ring
  exact Weights.hasBlock (n := n)
    ⟨1,t 0,t 1,t 2,slope n t,-1,by norm_num,ht 0,ht 1,ht 2,h₁,by norm_num,he,h₂⟩

def proj (A : Mat n) : Mat n := (1/2 : ℝ) • (1+A)

lemma proj_isProjection {A : Mat n} (h : Symmetry A) : IsStarProjection (proj A) := by
  constructor
  · show proj A * proj A = proj A
    unfold proj
    rw [smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,h.2]
    module
  · unfold IsSelfAdjoint proj
    rw [star_smul,star_trivial,star_add,star_one,h.1.star_eq]

theorem equal_projections (n : ℕ) :
    ∃ P Q R S : Mat n, IsStarProjection P ∧ IsStarProjection Q ∧
    IsStarProjection R ∧ IsStarProjection S ∧
    P + Q + R + S = (2+2/size n : ℝ) • (1 : Mat n) := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,he,_⟩ := equal_block n
  simp only [one_smul] at he
  refine ⟨proj A,proj B,proj C,proj D,proj_isProjection hA,proj_isProjection hB,
    proj_isProjection hC,proj_isProjection hD,?_⟩
  calc
    _ = (2:ℝ) • (1 : Mat n) + (1/2:ℝ) • (A + B + (C + D)) := by unfold proj; module
    _ = _ := by rw [he,smul_smul,← add_smul]; congr 1; ring

end SynchronousBinary.Tsirelson.Rigid
