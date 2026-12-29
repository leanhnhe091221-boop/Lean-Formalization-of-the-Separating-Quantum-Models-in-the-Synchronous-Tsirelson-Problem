import SynchronousBinary.Tsirelson.PentagonalSimilarity

/-! Identification of the variations in (13.5) and Appendix B. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Band

theorem five_P (X : Phys) : chainP X = moveP X := by
  unfold chainP
  change _ = Matrix.diagonal (pushP X)
  congr 1
  funext i
  fin_cases i
  · have hi : Finset.Iio (0 : Fin 5) = ∅ := by decide
    change (if (0:ℕ) % 2 = 1 then ∑ k ∈ Finset.Iic (0:Fin 5), X k k
      else -(∑ k ∈ Finset.Iio (0:Fin 5), X k k)) = pushP X 0
    norm_num [hi,pushP]
  · have hi : Finset.Iic (1 : Fin 5) = {0,1} := by decide
    change (if (1:ℕ) % 2 = 1 then ∑ k ∈ Finset.Iic (1:Fin 5), X k k
      else -(∑ k ∈ Finset.Iio (1:Fin 5), X k k)) = pushP X 1
    norm_num [hi,pushP]
  · have hi : Finset.Iio (2 : Fin 5) = {0,1} := by decide
    change (if (2:ℕ) % 2 = 1 then ∑ k ∈ Finset.Iic (2:Fin 5), X k k
      else -(∑ k ∈ Finset.Iio (2:Fin 5), X k k)) = -(X 0 0 + X 1 1)
    rw [hi,Finset.sum_insert (by decide),Finset.sum_singleton]
    norm_num
  · have hi : Finset.Iic (3 : Fin 5) = {0,1,2,3} := by decide
    change (if (3:ℕ) % 2 = 1 then ∑ k ∈ Finset.Iic (3:Fin 5), X k k
      else -(∑ k ∈ Finset.Iio (3:Fin 5), X k k)) = (X 0 0 + X 1 1 + X 2 2 + X 3 3)
    rw [hi,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    norm_num <;> ring
  · have hi : Finset.Iio (4 : Fin 5) = {0,1,2,3} := by decide
    change (if (4:ℕ) % 2 = 1 then ∑ k ∈ Finset.Iic (4:Fin 5), X k k
      else -(∑ k ∈ Finset.Iio (4:Fin 5), X k k)) = -(X 0 0 + X 1 1 + X 2 2 + X 3 3)
    rw [hi,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    norm_num <;> ring

theorem five_Q (X : Phys) (hx : X.trace = 0) : chainQ X = moveQ X := by
  rw [chainQ,five_P]
  change Matrix.diagonal X.diag - Matrix.diagonal (pushP X) = Matrix.diagonal (pushQ X)
  rw [Matrix.diagonal_sub]
  congr 1
  funext i
  simp [Matrix.trace,Fin.sum_univ_five] at hx
  fin_cases i <;> simp [pushQ,pushP] <;> linarith

theorem sim_P (X : Phys) : sim (chainP X) = moveP (sim X) := by
  rw [← five_P]
  simp [chainP]

theorem sim_Q (X : Phys) (hx : X.trace = 0) : sim (chainQ X) = moveQ (sim X) := by
  rw [← five_Q (sim X) (by simpa using hx),chainQ,chainQ,map_sub,sim_diagonal,
    sim_P,←five_P]
  congr 2
  ext
  simp

theorem five_gap (u : Inputs) (i j : Fin 5) :
    readMat u gap i j = (DPhys 2 j j - DPhys 2 i i)⁻¹ := by
  rw [read_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [DPhys,xPhys,bPhys,Rigid.size,Rigid.coord,gap,eval_zero,eval_rat]

theorem sim_J (u : Inputs) (X : Phys) :
    sim (chainJ (DPhys 2) X) = moveJ u (sim X) := by
  ext i j
  change wt i * (X i j / (DPhys 2 j j - DPhys 2 i i)) / wt j =
    readMat u gap i j * sim X i j
  rw [five_gap,sim_apply]
  ring

private theorem atThree (a b c d e : ℝ) : ![a,b,c,d,e] (3:Fin 5) = d := rfl
private theorem atTwo (a b c d e : ℝ) : ![a,b,c,d,e] (2:Fin 5) = c := rfl

theorem sim_rootT (X : Phys) :
    sim (rootT (DPhys 2) (TPhys 2) X) =
      moveT (moveP (sim X)) := by
  have hr := rx_pos
  have ht := tx_pos
  rw [← sim_P X,five_P]
  change _ = pushT (sim (Matrix.diagonal (pushP X)))
  rw [sim_diagonal]
  ext i j
  rw [sim_apply,rootT,Matrix.of_apply,TPhys_apply,five_P]
  fin_cases i <;> fin_cases j
  all_goals norm_num [pushT,moveP,pushP,wt,Rigid.leftFlip,xPhys,DPhys,
    Rigid.coord,bPhys,Rigid.size,← show rx = Real.sqrt (64/25) from rfl,
    ← show tx = Real.sqrt (96/25) from rfl]
  all_goals try field_simp
  all_goals try ring_nf
  all_goals simp only [rx_sq,tx_sq,atThree,atTwo] <;> ring

theorem sim_rootR (X : Phys) (hx : X.trace = 0) :
    sim (rootR (bPhys 2) (DPhys 2) (RPhys 2) X) =
      moveR (moveQ (sim X)) := by
  have hr := rx_pos
  have ht := tx_pos
  rw [← sim_Q X hx,five_Q X hx]
  change _ = pushR (sim (Matrix.diagonal (pushQ X)))
  rw [sim_diagonal]
  ext i j
  rw [sim_apply,rootR,Matrix.of_apply,RPhys_apply,five_Q X hx]
  fin_cases i <;> fin_cases j
  all_goals norm_num [pushR,moveQ,pushQ,wt,Rigid.rightFlip,xPhys,DPhys,
    Rigid.coord,bPhys,Rigid.size,← show rx = Real.sqrt (64/25) from rfl,
    ← show tx = Real.sqrt (96/25) from rfl]
  all_goals try field_simp
  all_goals try ring_nf
  all_goals simp only [rx_sq,tx_sq,atThree,atTwo] <;> ring
