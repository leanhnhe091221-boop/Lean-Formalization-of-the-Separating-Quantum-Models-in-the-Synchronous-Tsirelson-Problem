import SynchronousBinary.Tsirelson.DistancesDerivative

/-! The second off-diagonal of TR + RT has the same formula on
both parities, as a product of two neighboring edge amplitudes. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix Response
open Rigid (Site leftFlip rightFlip)
set_option maxHeartbeats 1000000
variable {n : ℕ}

def edgeWeight (n : ℕ) (r : ℝ) := Real.sqrt (4 - ((r+1) * bPhys n - 2)^2)
def amplitude (n k : ℕ) (i : ℤ) :=
  edgeWeight n ((k:ℝ) + i) * edgeWeight n ((k:ℝ) + i + 1)

theorem edgeWeight_bound (n : ℕ) (r : ℝ) : |edgeWeight n r| ≤ 2 := by
  rw [edgeWeight, abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [sq_nonneg ((r+1) * bPhys n - 2)]⟩

theorem amplitude_bound (n k : ℕ) (i : ℤ) : |amplitude n k i| ≤ 4 := by
  rw [amplitude,abs_mul, show (4:ℝ) = 2*2 by norm_num]
  exact mul_le_mul (edgeWeight_bound _ _) (edgeWeight_bound _ _) (abs_nonneg _) (by norm_num)

theorem edgeWeight_limit (r : ℝ) :
    Tendsto (fun a : ℕ => edgeWeight (2*a) ((2*a:ℕ) + r)) atTop (𝓝 2) := by
  have h := bPhys_zero.const_mul (r+1/2)
  rw [mul_zero] at h
  have ht := ((tendsto_const_nhds (x:=(4:ℝ))).sub (h.pow 2)).sqrt
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards with a
  have he : (((2*a:ℕ):ℝ) + r + 1) * bPhys (2*a) - 2 = (r+1/2) * bPhys (2*a) := by
    linear_combination (1/2) * grid_size (2*a)
  rw [edgeWeight,he]

theorem amplitude_limit (i : ℤ) :
    Tendsto (fun a : ℕ => amplitude (2*a) (2*a) i) atTop (𝓝 4) := by
  rw [show (4:ℝ) = 2*2 by norm_num]
  simpa only [amplitude,add_assoc] using
    (edgeWeight_limit (i:ℝ)).mul (edgeWeight_limit ((i:ℝ)+1))

def coupling (n : ℕ) := TPhys n * RPhys n + RPhys n * TPhys n

theorem coupling_symm (i j : Site n) : coupling n j i = coupling n i j := by
  have ht : (coupling n)ᵀ = coupling n := by
    rw [coupling, transpose_add, transpose_mul, transpose_mul, TPhys_symm, RPhys_symm,
      add_comm (RPhys n * TPhys n)]
  exact congrArg (fun M => M i j) ht

theorem coupling_off (i j : Site n) (h : i.val + 2 ≠ j.val) (h' : j.val + 2 ≠ i.val) :
    coupling n i j = 0 := by
  rw [coupling, Matrix.add_apply,(sparse_T n).mul_apply,(sparse_R n).mul_apply]
  have hp (i : Site n) : (leftFlip i).val =
      if i.val % 2 = 0 then i.val-1 else i.val+1 := rfl
  have hq (i : Site n) : (rightFlip i).val =
      if i.val % 2 = 1 then i.val-1 else min (i.val+1) (2*n) := rfl
  have h₁ : TPhys n i (leftFlip i) * RPhys n (leftFlip i) j = 0 := by
    by_cases e : leftFlip i = i
    · rw [e,TPhys_diag,zero_mul]
    by_cases e' : rightFlip (leftFlip i) = leftFlip i
    · by_cases f : leftFlip i = j
      · subst j
        rw [RPhys_diag,mul_zero]
      · rw [(sparse_R n).off _ _ (by rwa [e']),mul_zero]
    rw [(sparse_R n).off,mul_zero]
    have hpf := hp i
    have hqf := hq (leftFlip i)
    simp only [Ne,Fin.ext_iff] at e e' ⊢
    split_ifs at hpf hqf <;> omega
  rw [h₁,zero_add]
  by_cases e : rightFlip i = i
  · rw [e,RPhys_diag,zero_mul]
  by_cases e' : leftFlip (rightFlip i) = rightFlip i
  · by_cases f : rightFlip i = j
    · subst j
      rw [TPhys_diag,mul_zero]
    · rw [(sparse_T n).off _ _ (by rwa [e']),mul_zero]
  rw [(sparse_T n).off,mul_zero]
  have hqf := hq i
  have hpf := hp (rightFlip i)
  simp only [Ne,Fin.ext_iff] at e e' ⊢
  split_ifs at hpf hqf <;> omega

theorem coupling_upper (i j : Site n) (h : i.val+2 = j.val) :
    coupling n i j = edgeWeight n (i.val:ℝ) * edgeWeight n ((i.val:ℝ)+1) := by
  let l : Site n := ⟨i.val+1,by omega⟩
  have hl : l.val = i.val+1 := rfl
  rw [coupling, Matrix.add_apply,(sparse_T n).mul_apply,(sparse_R n).mul_apply]
  by_cases he : i.val % 2 = 0
  · have ea : rightFlip i = l := by
      ext
      simp only [rightFlip]
      split <;> omega
    have eb : leftFlip l = j := by
      ext
      simp only [leftFlip]
      split <;> omega
    have ec : rightFlip (leftFlip i) ≠ j := by
      simp only [Ne, Fin.ext_iff,rightFlip,leftFlip]
      split_ifs <;> omega
    rw [(sparse_R n).off _ _ ec,mul_zero,zero_add,ea,RPhys_apply,TPhys_apply,
      if_pos ea,if_pos eb]
    have hex : bPhys n - xPhys i = (i.val+1 : ℝ) * bPhys n - 2 := by
      rw [xPhys,Rigid.coord,if_pos he]
      ring
    rw [hex, xPhys,Rigid.coord,if_neg (show l.val%2 ≠ 0 by omega), hl, Nat.cast_add,
      Nat.cast_one]
    rfl
  · have ea : leftFlip i = l := by
      ext
      simp only [leftFlip]
      split <;> omega
    have eb : rightFlip l = j := by
      ext
      simp only [rightFlip]
      split <;> omega
    have ec : leftFlip (rightFlip i) ≠ j := by
      simp only [Ne, Fin.ext_iff,leftFlip,rightFlip]
      split_ifs <;> omega
    rw [(sparse_T n).off _ _ ec,mul_zero,add_zero,ea,TPhys_apply,RPhys_apply,
      if_pos ea,if_pos eb]
    have hex : bPhys n - xPhys l = (l.val+1 : ℝ) * bPhys n - 2 := by
      rw [xPhys,Rigid.coord,if_pos (show l.val%2 = 0 by omega)]
      ring
    rw [hex,xPhys,Rigid.coord,if_neg he,hl,Nat.cast_add,Nat.cast_one]
    rfl

end SynchronousBinary.Tsirelson.Band.Distances
