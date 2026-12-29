import SynchronousBinary.Tsirelson.ContrastGauge
import SynchronousBinary.Tsirelson.ContrastMatching

/-! A physical lift of every traceless symmetric velocity. The first pair is
rotated by the generator J, while the second pair moves only on its edges. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Response
set_option maxHeartbeats 1600000
variable {d n : ℕ}

def Single (S V A : Mat d) : Prop :=
  Vᵀ = V ∧ anti S V = 0 ∧ anti S A + (V*V + V*V) = 0

theorem Single.rot {S V A J : Mat d} (h : Single S V A)
    (hs : S*S=1) (ht : Sᵀ=S) (hj : Jᵀ = -J) :
    Single S (rotV J S V) (rotA J S V A) := by
  refine ⟨?_,rot_square hs h.2.1 h.2.2 J⟩
  simp [rotV,bracket,ht,hj,h.1]
  abel

theorem Motion.lift {S U D T P L A : Mat d} (m : Motion D T P L A)
    (hs : S+U = D) (hu : S-U = T) :
    ∃ V W C E : Mat d, Single S V C ∧ Single U W E ∧
      V+W = P ∧ V-W = L ∧ C+E = 0 ∧ C-E = A := by
  let V := (1/2:ℝ) • (P+L)
  let W := (1/2:ℝ) • (P-L)
  let C := (1/2:ℝ) • A
  have hp : V+W = P := by unfold V W; module
  have hl : V-W = L := by unfold V W; module
  have ha : C-(-C) = A := by unfold C; module
  refine ⟨V,W,C,-C,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,hp,hl,add_neg_cancel _,ha⟩
  · simp [V,m.Ps,m.Ls]
  · have e₁ := m.orth
    have e₂ := m.orth'
    have e₃ := m.tangent
    rw [← hs,← hl] at e₁
    rw [← hu,← hp] at e₂
    rw [← hs,← hp,← hu,← hl] at e₃
    calc
      _ = (1/4:ℝ) • ((anti (S+U) (V-W)) + (anti (V+W) (S-U)) +
          (anti (S+U) (V+W) + anti (S-U) (V-W))) := by
            simp only [anti,mul_add,add_mul,mul_sub,sub_mul]
            module
      _ = 0 := by rw [e₁,e₂,e₃]; simp
  · calc
      _ = (1/4:ℝ) • (anti D A + (anti T A + (P*P + P*P) + (L*L + L*L)) +
          anti P L + anti P L) := by
            rw [← hs,← hu,← hp,← hl,← ha]
            simp only [anti,mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul]
            module
      _ = 0 := by rw [m.acc,m.accel,m.cross]; simp
  · simp [W,m.Ps,m.Ls]
  · calc
      _ = (1/4:ℝ) • ((anti D P + anti T L) - anti D L - anti P T) := by
            rw [← hs,← hu,← hp,← hl]
            simp only [anti,mul_add,add_mul,mul_sub,sub_mul]
            module
      _ = 0 := by rw [m.tangent,m.orth,m.orth']; simp
  · calc
      _ = (1/4:ℝ) • ((anti T A + (P*P + P*P) + (L*L + L*L)) -
          anti D A - anti P L - anti P L) := by
            rw [← hs,← hu,← hp,← hl,← ha]
            simp only [anti,mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul]
            module
      _ = 0 := by rw [m.acc,m.accel,m.cross]; simp

theorem lift_chain (X : Mat (2*n+1)) (hx : trace X = 0) (hs : Xᵀ = X) :
    let D := DPhys n
    let T := TPhys n
    let R := RPhys n
    let J := chainJ D X
    let P := chainP X
    let Q := chainQ X
    let L := rootT D T X
    let N := rootR (bPhys n) D R X
    let A := acceleration T P L
    let C := acceleration R Q N
    ∃ v a, Jet n v a ∧ v 0+v 1 = rotV J D P ∧ v 2+v 3 = Q ∧
      v 0-v 1 = rotV J T L ∧ v 2-v 3 = N ∧
      a 0+a 1 = rotA J D P 0 ∧ a 2+a 3 = 0 ∧
      a 0-a 1 = rotA J T L A ∧ a 2-a 3 = C := by
  obtain ⟨v,w,a,b,hv,hw,hp,hl,ha,hb⟩ :=
    (left_motion X).lift (sPhys_sum_left n) (sPhys_dif_left n)
  obtain ⟨u,z,e,f,hu,hz,hq,hn,he,hf⟩ :=
    (right_motion X hx).lift (sPhys_sum_right n) (sPhys_dif_right n)
  let J := chainJ (DPhys n) X
  have hj : Jᵀ = -J := by
    ext i j
    have hij : X j i = X i j := congrFun (congrFun hs i) j
    simp only [J,chainJ,transpose_apply,of_apply,Matrix.neg_apply,hij,← div_neg,neg_sub]
  let V := ![rotV J (sPhys n 0) v,rotV J (sPhys n 1) w,u,z]
  let W := ![rotA J (sPhys n 0) v a,rotA J (sPhys n 1) w b,e,f]
  have hall (i) : Single (sPhys n i) (V i) (W i) := by
    fin_cases i
    · exact hv.rot (sPhys_sq _ _) (sPhys_symm _ _) hj
    · exact hw.rot (sPhys_sq _ _) (sPhys_symm _ _) hj
    · exact hu
    · exact hz
  refine ⟨V,W,⟨fun i => (hall i).1,fun i => (hall i).2.1,fun i => (hall i).2.2⟩,
    ?_,hq,?_,hn,?_,he,?_,hf⟩
  · exact (rotV_add _ _ _ _ _).trans (by rw [sPhys_sum_left,hp])
  · exact (rotV_sub _ _ _ _ _).trans (by rw [sPhys_dif_left,hl])
  · exact (rotA_add _ _ _ _ _ _ _).trans (by rw [sPhys_sum_left,hp,ha])
  · exact (rotA_sub _ _ _ _ _ _ _).trans (by rw [sPhys_dif_left,hl,hb])

end SynchronousBinary.Tsirelson.Band.Contrast
