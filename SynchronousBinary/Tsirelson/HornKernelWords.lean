import SynchronousBinary.Tsirelson.HornKernelDef

/-! Nonbacktracking words and their recurrence on the kernel. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Walk
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] [DecidableEq I]

private def step : I × List I ↪ List I where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨i,v⟩ ⟨j,w⟩ h;simpa [Prod.mk.injEq] using h

def words (I : Type) [Fintype I] [DecidableEq I] : ℕ → Finset (List I)
  | 0 => {[]}
  | n+1 => ((Finset.univ ×ˢ words I n).filter (fun p => p.2.head? ≠ some p.1)).map step

theorem words_steps {n : ℕ} {w : List I} (h : w ∈ words I (n+1)) :
    ∃ (i : I) (v : List I), v ∈ words I n ∧ v.head? ≠ some i ∧ w = i :: v := by
  rw [words,Finset.mem_map] at h
  obtain ⟨⟨i,v⟩,hm,rfl⟩ := h
  rw [Finset.mem_filter,Finset.mem_product] at hm
  exact ⟨i,v,hm.1.2,hm.2,rfl⟩

theorem words_mem {n : ℕ} {w : List I} (h : w ∈ words I n) :
    w.length = n ∧ w.IsChain (· ≠ ·) := by
  induction n generalizing w with
  | zero =>
    simp only [words,Finset.mem_singleton] at h
    simp [h]
  | succ n ih =>
    obtain ⟨i,v,hv,he,rfl⟩ := words_steps h
    obtain ⟨hl,hc⟩ := ih hv
    refine ⟨by simp [hl],?_⟩
    cases v with
    | nil => simp
    | cons j v =>
      have hji : j ≠ i := by simpa using he
      exact List.isChain_cons_cons.mpr ⟨hji.symm,hc⟩

theorem words_sum {E : Type*} [AddCommMonoid E] (f : List I → E) (n : ℕ) :
    (∑ w ∈ words I (n+1), f w) =
      ∑ i, ∑ w ∈ words I n, if w.head? = some i then 0 else f (i :: w) := by
  rw [words,Finset.sum_map,Finset.sum_filter,Finset.sum_product]
  simp only [step,Function.Embedding.coeFn_mk,ite_not]

variable {B : Type*} [CStarAlgebra B] (X : I → B)

def eval (w : List I) := (w.map X).prod
def first (w : List I) := (w.head?.map X).getD 0
def Q (n : ℕ) := ∑ w ∈ words I n, eval X w
def mass := ∑ i, X i * X i

omit [Fintype I] [DecidableEq I] in
@[simp] theorem eval_cons (i : I) (w : List I) : eval X (i::w) = X i * eval X w := by
  simp [eval]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem first_cons (i : I) (w : List I) : first X (i::w) = X i := rfl

@[simp] theorem Q_zero : Q X 0 = 1 := by simp [Q,words,eval]

private theorem sum_off (Y : I → B) (n : ℕ) (Z : List I → B)
    (hz : ∀ i w, Z (i::w) = Y i) :
    (∑ i, ∑ w ∈ words I (n+1), if w.head? = some i then 0 else Y i * eval X w) =
      (∑ i, Y i) * Q X (n+1) - ∑ w ∈ words I (n+1), Z w * eval X w := by
  rw [Finset.sum_comm,Q,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨j,v,_,_,rfl⟩ := words_steps hw
  rw [hz,Finset.sum_mul]
  simp only [List.head?_cons,Option.some.injEq,
    show ∀ i : I, (if j = i then 0 else Y i * eval X (j :: v)) =
      Y i * eval X (j::v) - (if j = i then Y i * eval X (j::v) else 0) from
        fun i => by split <;> simp,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

theorem Q_two :
    Q X 2 = (∑ i, X i) * Q X 1 - mass X := by
  rw [Q,words_sum]
  simp only [eval_cons]
  rw [sum_off X X 0 (first X) (first_cons X),words_sum]
  simp [words,eval,mass]

theorem Q_step {c : ℝ} (hx : ∀ i, X i * X i * X i = c • X i) (n : ℕ) :
    Q X (n+3) = (∑ i, X i) * Q X (n+2) -
      (mass X * Q X (n+1) - c • Q X (n+1)) := by
  rw [Q,words_sum]
  simp only [eval_cons]
  rw [sum_off X X (n+1) (first X) (first_cons X),words_sum]
  simp only [eval_cons,first_cons,←mul_assoc]
  rw [sum_off X (fun i => X i * X i) n (fun w => first X w * first X w) (by intros;rfl)]
  have h (w : List I) (hw : w ∈ words I (n+1)) :
      first X w * first X w * eval X w = c • eval X w := by
    obtain ⟨i,v,_,_,rfl⟩ := words_steps hw
    rw [first_cons,eval_cons,←mul_assoc,hx,smul_mul_assoc]
  rw [Finset.sum_congr rfl h,←Finset.smul_sum]
  rfl

theorem Q_kernel {c : ℝ} (hx : ∀ i, X i * X i * X i = c • X i)
    {K : B} (hkg : K * mass X = K) (hk : K * (∑ i, X i) = 0) (n : ℕ) :
    K * Q X (2*(n+1)) = ((-1:ℝ)^(n+1) * (1-c)^n) • K := by
  induction n with
  | zero =>
    norm_num only [Nat.zero_add,mul_one,pow_one,pow_zero]
    rw [Q_two,mul_sub,←mul_assoc,hk,zero_mul,hkg,zero_sub,neg_smul,one_smul]
  | succ n ih =>
    rw [show 2*(n+1+1) = (2*n+1)+3 by omega,Q_step X hx,
      mul_sub,←mul_assoc,hk,zero_mul,zero_sub,mul_sub,←mul_assoc,hkg,mul_smul_comm,
      show 2*n+1+1 = 2*(n+1) by omega,ih,pow_succ (-1:ℝ) (n+1),pow_succ (1-c) n]
    module

end SynchronousBinary.Tsirelson.Weighted.Horn.Walk
