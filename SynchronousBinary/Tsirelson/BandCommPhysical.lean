import SynchronousBinary.Tsirelson.BandCommWindow
import SynchronousBinary.Tsirelson.BandParameters

/-! Matrices on the physical chain and their zero extensions to a moving
coordinate frame. The factor b is absorbed into the divided difference. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Matrix Response
open Rigid (Site leftFlip rightFlip)
set_option maxHeartbeats 1000000

variable {n : ℕ}
def level (n : ℕ) (i : ℤ) := if i%2 = 0 then (n:ℤ)-i else i-n

theorem b_spec (n : ℕ) : bPhys n * ((n:ℝ)+1/2) = 2 := by
  unfold bPhys Rigid.size
  push_cast
  field_simp
  ring

theorem node_formula (i : Site n) :
    xPhys i = bPhys n * (1/2 + (level n i.val : ℝ)) := by
  unfold xPhys Rigid.coord level
  have hi : ((i.val:ℤ)%2 = 0) ↔ i.val%2 = 0 := by omega
  by_cases he : i.val%2=0 <;> simp [hi,he] <;> linarith only [b_spec n]

def gap (n k : ℕ) (i j : ℤ) :=
    (((level n (k+j) - level n (k+i) : ℤ) : ℝ))⁻¹

theorem gap_bound (n k : ℕ) (i j : ℤ) : |gap n k i j| ≤ 1 := by
  let a := level n (k+j) - level n (k+i)
  change |(a:ℝ)⁻¹| ≤ 1
  by_cases ha : a = 0
  · simp [ha]
  have hb : 1 ≤ |a| := by rw [le_abs]; omega
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hb)

def proj (x : Site n → ℝ) := vecMulVec x x
def skew (x : Site n → ℝ) := chainJ (DPhys n) (proj x)

def jet (n k : ℕ) (x : Seq) (i j : ℤ) := x i * x j * gap n k i j

theorem jet_site (x : Site n → ℝ) (k : ℕ) (i j : Site n) :
    jet n k (shifted x k) ((i.val:ℤ)-k) ((j.val:ℤ)-k) = bPhys n * skew x i j := by
  rw [jet,shifted_eq _ _ _ i (by omega), shifted_eq _ _ _ j (by omega),gap,
    add_sub_cancel,add_sub_cancel]
  simp only [skew,proj,chainJ,Matrix.of_apply,DPhys,Matrix.diagonal_apply_eq,node_formula,
    Matrix.vecMulVec_apply,Int.cast_sub]
  rw [show bPhys n*(1/2+(level n j.val:ℝ))-bPhys n*(1/2+(level n i.val:ℝ)) =
    bPhys n * ((level n j.val:ℝ)-(level n i.val:ℝ)) by ring]
  rw [div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ (bPhys_pos n).ne',div_eq_mul_inv]

def swap (b : ℤ) (i : Site n) := if b = 1 then leftFlip i else rightFlip i

def weight (n : ℕ) (b : ℤ) (i : Site n) :=
    Real.sqrt (4 - (if b = 1 then xPhys i else bPhys n - xPhys i)^2)

def matchM (n : ℕ) (b : ℤ) := if b = 1 then TPhys n else RPhys n
def vel (b : ℤ) (x : Site n → ℝ) := bracket (skew x) (matchM n b)

theorem weight_bound (n : ℕ) (b : ℤ) (i : Site n) : |weight n b i| ≤ 2 := by
  rw [weight,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith [sq_nonneg (if b = 1 then xPhys i else bPhys n - xPhys i)]⟩

theorem matchM_apply (b : ℤ) (i j : Site n) :
    matchM n b i j = if swap b i = j then weight n b i else 0 := by
  by_cases h : b = 1 <;> simp [matchM,weight,swap,h,TPhys_apply,RPhys_apply]

theorem matchM_symm (n : ℕ) (b : ℤ) : (matchM n b)ᵀ = matchM n b := by
  unfold matchM
  split
  · exact TPhys_symm _
  · exact RPhys_symm _

theorem vel_site (b : ℤ) (x : Site n → ℝ) (i j : Site n) :
    vel b x i j =
    skew x i (swap b j) * weight n b j - weight n b i * skew x (swap b i) j := by
  have h (k : Site n) := congrArg (fun A : Mat (2*n+1) => A j k) (matchM_symm n b)
  simp only [Matrix.transpose_apply] at h
  simp [vel,bracket,Matrix.mul_apply,h,matchM_apply,mul_ite,ite_mul]

def jump (k : ℕ) (b i : ℤ) := if ((k:ℤ)+i)%2 = b then i+1 else i-1

theorem jump_swap (k : ℕ) {b : ℤ} (hb : b = 0 ∨ b = 1) (i : Site n)
    (hw : weight n b i ≠ 0) :
    jump k b ((i.val:ℤ)-k) = ((swap b i).val:ℤ)-k := by
  rcases hb with rfl|rfl
  · have hi : i ≠ Fin.last (2*n) := by
      intro h; subst i
      exact hw (by norm_num [weight,xPhys_last])
    simp only [ne_eq,Fin.ext_iff,Fin.val_last] at hi
    simp only [jump,swap,rightFlip,if_neg (by norm_num : (0:ℤ) ≠ 1)]
    split_ifs <;> omega
  · have hi : i ≠ 0 := by
      intro h; subst i
      exact hw (by norm_num [weight,xPhys_first])
    simp only [ne_eq,Fin.ext_iff,Fin.val_zero] at hi
    simp only [jump,swap,leftFlip,if_true]
    split_ifs <;> omega

def turn (n k : ℕ) (b : ℤ) (x : Seq) (i j : ℤ) :=
    jet n k x i (jump k b j) * shifted (weight n b) k j -
    shifted (weight n b) k i * jet n k x (jump k b i) j

theorem turn_site (x : Site n → ℝ) (k : ℕ) {b : ℤ} (hb : b=0 ∨ b=1) (i j : Site n) :
    turn n k b (shifted x k) ((i.val:ℤ)-k) ((j.val:ℤ)-k) = bPhys n * vel b x i j := by
  rw [turn,shifted_eq _ _ _ j (by omega),shifted_eq _ _ _ i (by omega),vel_site,
    mul_sub]
  congr 1
  · by_cases h : weight n b j = 0
    · simp [h]
    · rw [jump_swap k hb j h,jet_site,mul_assoc]
  · by_cases h : weight n b i = 0
    · simp [h]
    · rw [jump_swap k hb i h,jet_site,mul_left_comm]

theorem weight_shift (n k : ℕ) (b j : ℤ) : |shifted (weight n b) k j| ≤ 2 := by
  unfold shifted; split
  · exact weight_bound _ _ _
  · norm_num

theorem jet_bound (n k : ℕ) (x : Seq) (i j : ℤ) :
    jet n k x i j ^ 2 ≤ x i^2 * x j^2 := by
  have h := sq_le_sq.mpr ((gap_bound n k i j).trans (le_abs_self _))
  rw [jet,mul_pow,mul_pow]
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ x i^2 * x j^2 by positivity)

theorem jump_mass (x : Seq) (k : ℕ) (b i : ℤ) : x (jump k b i)^2 ≤ mass x i := by
  apply mass_ge
  unfold jump
  split <;> omega

theorem turn_control (n k : ℕ) (b : ℤ) (x : Seq) :
    Controlled x (turn n k b x) := by
  intro i j
  have h₁ : jet n k x i (jump k b j) ^ 2 ≤ mass x i * mass x j :=
    (jet_bound _ _ _ _ _).trans (mul_le_mul (mass_ge x i i (.inr (.inl rfl)))
      (jump_mass _ _ _ _) (sq_nonneg _) (mass_nonneg _ _))
  have h₂ : jet n k x (jump k b i) j ^ 2 ≤ mass x i * mass x j :=
    (jet_bound _ _ _ _ _).trans (mul_le_mul (jump_mass _ _ _ _)
      (mass_ge x j j (.inr (.inl rfl))) (sq_nonneg _) (mass_nonneg _ _))
  have hw (a : ℤ) := sq_le_sq.mpr ((weight_shift n k b a).trans (le_abs_self _))
  have h₃ := mul_le_mul h₁ (hw j) (sq_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
  have h₄ := mul_le_mul (hw i) h₂ (sq_nonneg _) (sq_nonneg _)
  rw [←mul_pow] at h₃ h₄
  let r := jet n k x i (jump k b j) * shifted (weight n b) k j
  let s := shifted (weight n b) k i * jet n k x (jump k b i) j
  change (r-s)^2 ≤ 16*(mass x i * mass x j)
  change r^2 ≤ _ at h₃
  change s^2 ≤ _ at h₄
  nlinarith only [h₃,h₄,sq_nonneg (r+s)]

theorem rank_control (x : Seq) : Controlled x (AppendixB.rankOne x) := by
  intro i j
  have h := mul_le_mul (mass_ge x i i (.inr (.inl rfl))) (mass_ge x j j (.inr (.inl rfl)))
    (sq_nonneg _) (mass_nonneg _ _)
  rw [AppendixB.rankOne,mul_pow,env]
  change _ ≤ 16 * (mass x i * mass x j)
  linarith [mul_nonneg (mass_nonneg x i) (mass_nonneg x j)]

def Aligned {d : ℕ} (k : ℕ) (A : Mat d) (F : Tile) :=
  ∀ i j : Fin d, F ((i.val:ℤ)-k) ((j.val:ℤ)-k) = A i j

def Vanishes (d k : ℕ) (F : Tile) :=
  ∀ i j : ℤ, (¬(0 ≤ (k:ℤ)+i ∧ (k:ℤ)+i < d)) ∨
      (¬(0 ≤ (k:ℤ)+j ∧ (k:ℤ)+j < d)) → F i j = 0

theorem turn_zero (x : Site n → ℝ) (k : ℕ) (b : ℤ) :
    Vanishes (2*n+1) k (turn n k b (shifted x k)) := by
  intro i j h
  rcases h with h|h <;> simp only [turn,jet,shifted,dif_neg h] <;> simp

theorem turn_aligned (x : Site n → ℝ) (k : ℕ) {b : ℤ} (hb : b = 0 ∨ b = 1) :
    Aligned k (bPhys n • vel b x) (turn n k b (shifted x k)) := turn_site x k hb

theorem rank_zero (x : Site n → ℝ) (k : ℕ) :
    Vanishes (2*n+1) k (AppendixB.rankOne (shifted x k)) := by
  intro i j h
  rcases h with h|h <;> simp only [AppendixB.rankOne,shifted,dif_neg h] <;> simp

theorem rank_aligned (x : Site n → ℝ) (k : ℕ) :
    Aligned k (proj x) (AppendixB.rankOne (shifted x k)) := by
  intro i j
  rw [AppendixB.rankOne,shifted_eq _ _ _ i (by omega),shifted_eq _ _ _ j (by omega)]
  rfl

theorem paired_trace {d k : ℕ} {A B : Mat d} {F G : Tile}
    (h0 : Vanishes d k F) (h1 : Aligned k A F) (h2 : Aligned k B G) :
    HasSum (pairing F G) (trace (A * B)) := by
  let e : Fin d × Fin d → Pair := fun p => ((p.1.val:ℤ) - k,(p.2.val:ℤ) - k)
  have he : Function.Injective e := by
    intro i j hij
    simp [e] at hij
    exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  apply (he.hasSum_iff _).mp
  · have h := hasSum_fintype (fun p : Fin d × Fin d => A p.1 p.2 * B p.2 p.1)
    rw [Fintype.sum_prod_type] at h
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact h.congr_fun fun p => by simp [Function.comp,pairing,e,h1 _ _,h2 _ _]
  · rintro ⟨i,j⟩ h
    have hz : F i j = 0 := by
      apply h0
      by_contra! hn
      exact h ⟨(⟨((k:ℤ)+i).toNat,by omega⟩,⟨((k:ℤ)+j).toNat,by omega⟩),by
        ext <;> simp only [e] <;> omega⟩
    simp [pairing,hz]
end SynchronousBinary.Tsirelson.Band.CommWindow
