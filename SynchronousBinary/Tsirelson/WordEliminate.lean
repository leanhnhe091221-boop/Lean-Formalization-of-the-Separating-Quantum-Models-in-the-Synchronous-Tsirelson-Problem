import SynchronousBinary.Tsirelson.WordCorner

/-! Removal of the least eigenvalue in (9.6), of the star in (10.1), and
of the diamond in (10.3), using the two row sums and equal diagonal moments. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset ScalarTrace

variable {ι : Type*}

def cut (C : Option ι → Option ι → ℝ) (i j : ι) : ℝ :=
  C (some i) (some j) - C (some i) none - C none (some j) + C none none

def row (C : Option ι → Option ι → ℝ) (i : Option ι) : ℝ :=
  C i none - C none none / 2

def pad (D : ι → ι → ℝ) (i j : Option ι) : ℝ :=
  i.elim 0 fun a => j.elim 0 (D a)

theorem decompose (C : Option ι → Option ι → ℝ)
    (hC : ∀ i j, C i j = C j i) (i j : Option ι) :
    C i j = pad (cut C) i j + row C i + row C j := by
  have hh (j : ι) := hC none (some j)
  cases i <;> cases j <;> simp only [pad,Option.elim,cut,row,hh] <;> ring

variable [Fintype ι]

theorem remove_row (C X : Option ι → Option ι → ℝ)
    (hC : ∀ i j, C i j = C j i) (hX : ∀ i j, X i j = X j i)
    (s : ℝ) (x : Option ι → ℝ) (h : ∀ i, (∑ j, X i j) = s * x i) :
    (∑ i, ∑ j, C i j * X i j) =
      (∑ i, ∑ j, cut C i j * X (some i) (some j)) +
        ∑ i, (2*s*row C i) * x i := by
  have ha : (∑ i, ∑ j, pad (cut C) i j * X i j) =
      ∑ i, ∑ j, cut C i j * X (some i) (some j) := by
    simp [Fintype.sum_option,pad]
  have hb : (∑ i, ∑ j, row C j * X i j) = ∑ i, ∑ j, row C i * X i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hX j i]
  calc
    _ = ∑ i, ∑ j, (pad (cut C) i j + row C i + row C j) * X i j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← decompose C hC]
    _ = _ := by
      simp only [add_mul,sum_add_distrib,ha,hb,add_assoc]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,h]
      ring


theorem linear_remove (f x : Option ι → ℝ) (κ : ℝ) (h : ∑ i, x i = κ) :
    (∑ i, f i * x i) = f none * κ +
      ∑ i, (f (some i)-f none) * x (some i) := by
  rw [← h,Fintype.sum_option,Fintype.sum_option]
  simp only [sub_mul,sum_sub_distrib,mul_add,← mul_sum]
  ring

variable [DecidableEq ι]

def cutX (H N : Option ι → Option ι → ℝ) (i j : ι) : ℝ :=
  if i = j then cut H i i + cut N i i else cut H i j

def cutY (N : Option ι → Option ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else cut N i j

def balance (κ : ℝ) (H N : Option ι → Option ι → ℝ) (f : Option ι → ℝ)
    (i : Option ι) : ℝ := f i + 2*κ*row H i + 2*row N i

def residual (κ : ℝ) (H N : Option ι → Option ι → ℝ) (f : Option ι → ℝ)
    (i : ι) : ℝ := balance κ H N f (some i) - balance κ H N f none

omit [Fintype ι] [DecidableEq ι] in
theorem residual_free (κ : ℝ) (H N : Option ι → Option ι → ℝ) (c : ℝ)
    (g : ι → ℝ) :
    ∃ f : Option ι → ℝ, f none = c ∧ residual κ H N f = g := by
  refine ⟨fun a => a.elim c fun i => g i + (c + 2*κ*row H none + 2*row N none) -
    2*κ*row H (some i) - 2*row N (some i),rfl,?_⟩
  funext i
  simp only [residual,balance,Option.elim]
  ring

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

omit [DecidableEq ι] in
lemma corner_rows (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (V : Option ι → A) (B E : A) (κ : ℝ) (he : τ E = 1)
    (hs : ∀ i, V i * B = V i) (he' : ∀ i, E * V i = V i)
    (hX : ∑ i, X V i = κ • E) (hY : ∑ i, Y V i = B) :
    (∑ i, τ (X V i)) = κ ∧
    (∀ i, (∑ j, τ (X V i * X V j)) = κ * τ (X V i)) ∧
    (∀ i, (∑ j, τ (Y V i * Y V j)) = 1 * τ (X V i)) := by
  refine ⟨by rw [← map_sum,hX,map_smul,he,smul_eq_mul,mul_one],?_,?_⟩
  · intro i
    rw [← map_sum,← mul_sum,hX,cyc,smul_mul_assoc,map_smul,smul_eq_mul]
    simp only [X,← mul_assoc,he']
  · intro i
    rw [← map_sum,← mul_sum,hY,one_mul,(trace_moments τ cyc V i i).1]
    simp only [Y,mul_assoc,hs]


/-- A single elimination performs all three substitutions; the constant
is independent of the tuple, including in an arbitrary normalized corner. -/
theorem corner_eliminate (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (V : Option ι → A) (B E : A) (κ : ℝ) (he : τ E = 1)
    (hs : ∀ i, V i * B = V i) (he' : ∀ i, E * V i = V i)
    (hX : ∑ i, X V i = κ • E) (hY : ∑ i, Y V i = B)
    (H N : Option ι → Option ι → ℝ) (f : Option ι → ℝ)
    (hH : ∀ i j, H i j = H j i) (hN : ∀ i j, N i j = N j i) :
    cornerScore τ V H N f = balance κ H N f none * κ +
      cornerScore τ (fun i => V (some i)) (cutX H N) (cutY N) (residual κ H N f) := by
  obtain ⟨h,h₁,h₂⟩ := corner_rows τ cyc V B E κ he hs he' hX hY
  have e₁ := remove_row H (fun i j => τ (X V i * X V j)) hH
    (fun i j => cyc _ _) κ (fun i => τ (X V i)) h₁
  have e₂ := remove_row N (fun i j => τ (Y V i * Y V j)) hN
    (fun i j => cyc _ _) 1 (fun i => τ (X V i)) h₂
  have e₃ := linear_remove (balance κ H N f) (fun i => τ (X V i)) κ h
  have e₄ (i j : ι) :
      cutX H N i j * τ (X (fun i => V (some i)) i * X (fun i => V (some i)) j) +
        cutY N i j * τ (Y (fun i => V (some i)) i * Y (fun i => V (some i)) j) =
      cut H i j * τ (X V (some i) * X V (some j)) +
        cut N i j * τ (Y V (some i) * Y V (some j)) := by
    change cutX H N i j * τ (X V (some i) * X V (some j)) +
      cutY N i j * τ (Y V (some i) * Y V (some j)) = _
    by_cases hij : i = j
    · subst j
      simp only [cutX,cutY,if_true,zero_mul,add_zero,add_mul,← sq,
        (trace_moments τ cyc V (some i) (some i)).2.1]
    · simp only [cutX,cutY,if_neg hij]
  unfold cornerScore residual
  simp only [e₄,sum_add_distrib]
  rw [e₁,e₂]
  change _ = _ + ((∑ i, (balance κ H N f (some i) - balance κ H N f none) *
    τ (X V (some i))) + _)
  simp only [balance,add_mul,sum_add_distrib,mul_one] at e₃ ⊢
  linarith only [e₃]


omit [Fintype ι] in
/-- Formula (9.6), including the diagonal correction to the outer term. -/
theorem cut_formulas (H N : Option ι → Option ι → ℝ)
    (hs : ∀ i j, N i j = N j i) (hd : ∀ i, N i i = 0) (i j : ι) :
    cutX H N i j = cut H i j - (if i = j then 2*N (some i) none else 0) ∧
    cutY N i j = (if i = j then 0 else N (some i) (some j) - N (some i) none - N none (some j)) := by
  by_cases h : i = j
  · subst j
    simp only [cutX,cutY,if_true,cut,hd,hs none (some i)]
    constructor <;> first | rfl | trivial | ring_nf
  · simp only [cutX,cutY,if_neg h,cut,hd,add_zero,sub_zero,and_self]

end SynchronousBinary.Tsirelson.Word
