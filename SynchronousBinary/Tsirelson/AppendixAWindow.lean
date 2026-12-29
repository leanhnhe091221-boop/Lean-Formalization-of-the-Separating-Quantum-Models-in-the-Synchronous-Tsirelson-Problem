import SynchronousBinary.Tsirelson.AppendixASeam

/-! Rank transfer from the ten-site Jacobian to arbitrarily long paths. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Polynomial
variable {n : ℕ} {d : ℝ} {p : P} {ι : Type} [DecidableEq ι] [Fintype ι]

def combination (idx : ι → ℕ) (d : ℝ) (p : P) (c : Fin 9 → ℝ) : Matrix ι ι ℝ :=
  ∑ l, c l • tangent idx d p l.castSucc

theorem sum_jac (idx : ι → ℕ) (hd : d ≠ 0) (hr : Regular d p) (c : Fin 9 → ℝ) (k : ℕ) :
    ∑ l : Fin 9, c l * momentJac idx d p l.castSucc k =
      (k+1:ℝ) * trace ((fieldK idx d p)^k * combination idx d p c) := by
  simp only [combination,momentJac_eq idx hd hr,Finset.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem combo_front (d : ℝ) (p : P) (c : Fin 9 → ℝ) :
    (combination (siteIdx (n := n)) d p c).toBlocks₁₁ =
    combination (Fin.val : Site → ℕ) d p c := by
  ext i j
  change combination (siteIdx (n := n)) d p c (.inl i) (.inl j) = _
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,tangent,Matrix.of_apply,k_front]

theorem combo_down (hd : d ≠ 0) (e : ℝ) (c : Fin 9 → ℝ) (i : Fin n) (j : Site)
    (hj : j ≠ 9) :
    combination siteIdx d (test d e) c (.inr i) (.inl j) = 0 := by
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,tangent_down hd e _ i j hj,
    smul_zero, Finset.sum_const_zero]

theorem jac_nine (hd : d ≠ 0) (e : ℝ) (j : Site) :
    testJac d e 9 j = (j.val+1:ℝ) * (frontK d (test d e) 9 9)^j.val := by
  have ht : tangent (Fin.val : Site → ℕ) d (test d e) 9 = Matrix.single 9 9 1 := by
    ext a b
    rw [tangent_nine,Matrix.single_apply]
    simp [eq_comm]
  rw [testJac_eq,momentJac_eq _ hd (test_regular hd e),ht,trace_mul_comm,trace_single_mul,
    one_smul]
  exact congrArg _ (pow_row_diag (k_row hd e) j.val)

theorem front_independent (hd : d ≠ 0) (e : ℝ) (hdet : (testJac d e).det ≠ 0)
    (c : Fin 9 → ℝ) (z : ℝ)
    (h : ∀ k : ℕ, trace (frontK d (test d e) ^ k *
      combination Fin.val d (test d e) c) = (frontK d (test d e) 9 9)^k * z) :
    ∀ l, c l = 0 := by
  let c' : Site → ℝ := Fin.snoc c (-z)
  have he : ∑ l, c' l • (testJac d e).row l = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_def, Pi.zero_apply,
      smul_eq_mul,c']
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    change (∑ l : Fin 9, c l * momentJac (Fin.val : Site → ℕ) d (test d e) l.castSucc j.val) +
      -z * testJac d e 9 j = 0
    rw [sum_jac _ hd (test_regular hd _),jac_nine hd e]
    change (j.val+1:ℝ) * trace (frontK d (test d e)^j.val *
      combination Fin.val d (test d e) c) + _ = _
    rw [h]
    ring
  have hi := Fintype.linearIndependent_iff.mp (linearIndependent_rows_of_det_ne_zero hdet) c' he
  intro l
  simpa only [c', Fin.snoc_castSucc] using hi l.castSucc

theorem path_independent (hd : d ≠ 0) (e : ℝ) (hdet : (testJac d e).det ≠ 0)
    (ht : IsUnit (aeval (frontK d (test d e)) (pathK n d (test d e)).toBlocks₂₂.charpoly)) :
    LinearIndependent ℝ
      (fun l : Fin 9 => momentJac (siteIdx (n := n)) d (test d e) l.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let K := pathK n d (test d e)
  let B := combination (siteIdx (n := n)) d (test d e) c
  have hk : K = fromBlocks (frontK d (test d e)) K.toBlocks₁₂ 0 K.toBlocks₂₂ := by
    ext (i|i) (j|j)
    · exact k_front i j
    · rfl
    · exact k_down hd e i j
    · rfl
  have h (k : ℕ) : trace (K^k * B) = 0 := by
    have eq := congrFun hc k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      sum_jac _ hd (test_regular hd _)] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  rw [hk] at h
  apply front_independent hd e hdet c (trace B.toBlocks₁₁)
  intro k
  rw [← combo_front (n := n)]
  exact trace_block_derivative (k_row hd e) (combo_down hd e c) ht h k

theorem path_sep (n : ℕ) (hd : d ≠ 0) :
    ∀ᶠ e : ℝ in cofinite,
      IsUnit (aeval (frontK d (test d e)) (pathK n d (test d e)).toBlocks₂₂.charpoly) := by
  let b := fun j : Fin n => 2 * realX d (test d 0) (j.val+10)
  have hb : (pathK n d (test d 0)).toBlocks₂₂ = diagonal b := by
    rw [pathK,zero_field,toBlocks₂₂_diagonal]
    rfl
  have ht : RatM (fun e => (pathK n d (test d e)).toBlocks₂₂) :=
    fun i j => rat_field hd siteIdx (.inr i) (.inr j)
  refine eventual_separation (rat_field hd (Fin.val : Site → ℕ)) ht
    (zero_field d _) hb ?_
  intro i j he
  have eq := test_x_injective hd 0 (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  omega

end SynchronousBinary.Tsirelson.AppendixA
