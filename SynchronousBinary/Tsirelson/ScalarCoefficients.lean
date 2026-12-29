import SynchronousBinary.Tsirelson.ScalarSecond
import SynchronousBinary.Tsirelson.ArithmeticLine
import SynchronousBinary.Tsirelson.ThresholdPhysical

/-! ## The two distinguished labels and coefficients of §§9.3–10.1 -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
namespace Reduction

def starLabel : Option (Fin 7) → Fin 8
  | none => 7
  | some i => i.castSucc

def diamondLabel : Option (Option (Fin 5)) → Fin 7
  | none => 6
  | some i => digit i

def starEquiv : Option (Fin 7) ≃ Fin 8 := Equiv.ofBijective starLabel (by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide)

def diamondEquiv : Option (Option (Fin 5)) ≃ Fin 7 := Equiv.ofBijective diamondLabel (by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide)

variable (p : LengthVector) (M R : GapArray)
def firstM (a b) := replaceDiag (fun i => p i * M i i) M (starLabel a) (starLabel b)
def firstR (a b) := offDiag R (starLabel a) (starLabel b)

def c (i : Fin 7) := squareCoefficients p M R i.castSucc
def V (i j : Fin 7) := cutX (firstM p M) (firstR R) i j
def U (i j : Fin 7) := cutY (firstR R) i j
def d (a : Fin 7) := -2 * U R a 6 - 2 * V p M R a 6
def D (L : Fin 7 → ℕ) (a b) :=
  replaceDiag (fun i => L i * c p M R i) (U R) (diamondLabel a) (diamondLabel b)
def B (a b) := offDiag (V p M R) (diamondLabel a) (diamondLabel b)
def E := cutY (B p M R)

@[simp] lemma E_diag (i) : E p M R i i = 0 := by simp [E,cutY]

lemma symm_replace {I : Type} [DecidableEq I] (d : I → ℝ) (A : I → I → ℝ)
    (h : ∀ i j, A i j = A j i) (i j : I) :
    replaceDiag d A i j = replaceDiag d A j i := by
  by_cases e : i = j
  · rw [e]
  · rw [replaceDiag,replaceDiag,if_neg e,if_neg (Ne.symm e),h]

lemma firstM_symm (h : ∀ i j, M i j = M j i) (a b) : firstM p M a b = firstM p M b a :=
  symm_replace _ _ h _ _
lemma firstR_symm (h : ∀ i j, R i j = R j i) (a b) : firstR R a b = firstR R b a :=
  symm_replace (fun _ => 0) R h (starLabel a) (starLabel b)

lemma U_symm (h : ∀ i j, R i j = R j i) (i j) : U R i j = U R j i := by
  by_cases e : i = j
  · rw [e]
  · simp only [U,cutY,cut,if_neg e,if_neg (Ne.symm e)]
    rw [firstR_symm R h (some i) (some j),firstR_symm R h (some i) none,
      firstR_symm R h none (some j)]
    ring

lemma V_symm (h : ∀ i j, M i j = M j i) (i j) : V p M R i j = V p M R j i := by
  by_cases e : i = j
  · rw [e]
  · simp only [V,cutX,cut,if_neg e,if_neg (Ne.symm e)]
    rw [firstM_symm p M h (some i) (some j),firstM_symm p M h (some i) none,
      firstM_symm p M h none (some j)]
    ring

lemma V_diag (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i) (i) :
    V p M R i i = c p M R i := by
  have ne : i.castSucc ≠ (7:Fin 8) := (Fin.castSucc_lt_last i).ne
  simp only [V,cutX,cut,firstM,firstR,starLabel,offDiag,replaceDiag,if_true,
    if_neg ne,if_neg (Ne.symm ne),c,squareCoefficients,hM 7 i.castSucc,hR 7 i.castSucc]
  ring

lemma U_cross (i j : Fin 7) (h : i ≠ j) :
    U R i j = Threshold.Physical.U R i.castSucc j.castSucc := by
  have hi : i.castSucc ≠ (7:Fin 8) := (Fin.castSucc_lt_last i).ne
  have hj : j.castSucc ≠ (7:Fin 8) := (Fin.castSucc_lt_last j).ne
  have ne : i.castSucc ≠ j.castSucc := by exact fun e => h (Fin.castSucc_injective _ e)
  simp [U,cutY,cut,firstR,starLabel,offDiag,replaceDiag,ne,hi,Ne.symm hj,
    h,Threshold.Physical.U]

lemma digit_inj : Function.Injective digit := by unfold Function.Injective; decide
lemma digit_ne (a) : digit a ≠ 6 := by revert a; decide

variable (L : Fin 7 → ℕ)
lemma D_diag (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i) (a) :
    cutX (D p M R L) (B p M R) a a =
      secondDiag (c p M R) (d p M R) L (digit a) := by
  have hu := U_symm R hR 6 (digit a)
  have hv := V_symm p M R hM 6 (digit a)
  simp [cutX,cut,D,B,diamondLabel,replaceDiag,offDiag,digit_ne,Ne.symm (digit_ne a),
    d,secondDiag,hu,hv]
  ring

lemma D_cross (a b) (h : a ≠ b) :
    cutX (D p M R L) (B p M R) a b =
      U R (digit a) (digit b) - U R (digit a) 6 - U R 6 (digit b) +
      L 6 * c p M R 6 := by
  have n : digit a ≠ digit b := digit_inj.ne h
  simp [cutX,cut,D,diamondLabel,replaceDiag,digit_ne,Ne.symm (digit_ne b),h,n]

lemma D_symm (hR : ∀ i j, R i j = R j i) (a b) : D p M R L a b = D p M R L b a :=
  symm_replace _ _ (U_symm R hR) _ _

lemma B_symm (hM : ∀ i j, M i j = M j i) (a b) : B p M R a b = B p M R b a :=
  symm_replace (fun _ => 0) (V p M R) (V_symm p M R hM) (diamondLabel a) (diamondLabel b)

lemma D_eq (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i) :
    cutX (D p M R L) (B p M R) =
      Dformula (c p M R) (d p M R) (Threshold.Physical.d R) (Threshold.Physical.z R) L := by
  funext a b
  unfold Dformula
  split_ifs with h
  · subst b
    exact D_diag p M R L hM hR a
  rw [D_cross p M R L a b h]
  rcases a with _|i <;> rcases b with _|j
  · exact (h rfl).elim
  · rw [U_symm R hR (digit none) (digit (some j)),
      U_symm R hR (digit none) 6,U_symm R hR 6 (digit (some j)),
      U_cross _ _ _ (digit_inj.ne (Ne.symm h)),U_cross _ _ _ (Ne.symm (digit_ne none)),
      U_cross _ _ _ (digit_ne (some j)),sub_right_comm]
    rfl
  · rw [U_cross _ _ _ (digit_inj.ne h),U_cross _ _ _ (digit_ne (some i)),
      U_cross _ _ _ (Ne.symm (digit_ne none))]
    rfl
  · rw [U_cross _ _ _ (digit_inj.ne h),U_cross _ _ _ (digit_ne (some i)),
      U_cross _ _ _ (Ne.symm (digit_ne (some j)))]
    rfl

end Reduction
end SynchronousBinary.Tsirelson.ScalarTrace
