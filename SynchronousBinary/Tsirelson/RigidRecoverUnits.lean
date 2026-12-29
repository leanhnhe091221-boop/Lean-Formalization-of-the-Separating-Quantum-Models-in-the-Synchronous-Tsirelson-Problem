import SynchronousBinary.Tsirelson.RigidTraceStability

/-! The four amplified symmetries determine their matrix units algebraically,
including over the quotient by errors linear in the defect. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
  {E F : Site n → Site n → A}

lemma single_block (h : MatrixUnits E) (M : Mat n) (i j : Site n) :
    E i i * amplify E M * E j j = M i j • E i j := by
  simp only [amplify,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h.mul,
    apply_ite (fun x : A => x * E j j),zero_mul,smul_ite,smul_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro l _ hl; simp [hl.symm]

lemma diag_blocks (h : MatrixUnits E) (x : Site n → ℝ) (i : Site n) :
    E i i * amplify E (Matrix.diagonal x) = x i • E i i ∧
    amplify E (Matrix.diagonal x) * E i i = x i • E i i := by
  have he : amplify E (Matrix.diagonal x) = ∑ j, x j • E j j := by
    simp [amplify,Matrix.diagonal_apply,ite_smul]
  rw [he]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h.mul,smul_ite,
    smul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,and_self]

lemma diag_unique (he : MatrixUnits E) (hf : MatrixUnits F) {x : Site n → ℝ}
    (hx : Function.Injective x)
    (hd : amplify E (Matrix.diagonal x) = amplify F (Matrix.diagonal x)) :
    ∀ i, E i i = F i i := by
  have hz (i j : Site n) (hij : i ≠ j) : E i i * F j j = 0 := by
    have h : (x i-x j) • (E i i * F j j) = 0 := by
      rw [sub_smul,← smul_mul_assoc,← mul_smul_comm,← (diag_blocks he x i).1,
        ← (diag_blocks hf x j).2,hd,mul_assoc,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hx.ne hij))
  intro i
  calc
    _ = E i i * ∑ j, F j j := by rw [hf.sum,mul_one]
    _ = E i i * F i i := by
      rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      exact fun j _ h => hz i j h.symm
    _ = (∑ j, E j j) * F i i := by
      rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      exact fun j _ h => hz j i h
    _ = F i i := by rw [he.sum,one_mul]

theorem recover_units (he : MatrixUnits E) (hf : MatrixUnits F) (p : Weights n)
    (hs : amplify E p.first.S = amplify F p.first.S)
    (ht : amplify E p.first.T = amplify F p.first.T)
    (hu : amplify E p.second.S = amplify F p.second.S) :
    E=F := by
  have hsum (G : Site n → Site n → A) :
      amplify G (Matrix.diagonal p.x) =
        p.u • amplify G p.first.S + p.v • amplify G p.first.T := by
    rw [← show p.u • p.first.S + p.v • p.first.T = Matrix.diagonal p.x from p.first.sum_eq]
    simp only [amplify,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
      Finset.smul_sum,smul_smul]
  have hd := diag_unique he hf p.x_injective (by rw [hsum,hsum,hs,ht])
  have hedge (i j : Site n) (M : Mat n) (h : amplify E M = amplify F M)
      (hp : 0 < M i j) : E i j = F i j := by
    have h' : M i j • (E i j-F i j) = 0 := by
      rw [smul_sub,← single_block he,← single_block hf,h,hd,hd,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hp.ne')
  have hr (i : Site n) : E 0 i = F 0 i := by
    induction i using Fin.induction with
    | zero => exact hd 0
    | succ j ih =>
      have h : E j.castSucc j.succ = F j.castSucc j.succ :=
        (p.connected j).elim (hedge _ _ _ hs) (hedge _ _ _ hu)
      calc
        _ = E 0 j.castSucc * E j.castSucc j.succ := by rw [he.mul,if_pos rfl]
        _ = _ := by rw [ih,h,hf.mul,if_pos rfl]
  funext i j
  calc
    _ = star (E 0 i) * E 0 j := by rw [he.adj,he.mul,if_pos rfl]
    _ = _ := by rw [hr,hr,hf.adj,hf.mul,if_pos rfl]

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
