import SynchronousBinary.Tsirelson.RigidPhysicalBound

/-! The physical real matrix algebra and its four case-II projections. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
variable {n : ℕ} {B : Type*} [CStarAlgebra B] {F : Site n → Site n → B}

lemma amp_one (hf : Rigid.MatrixUnits F) : Rigid.amplify F (1:Mat n) = 1 := by
  simpa [Rigid.amplify,Matrix.one_apply,ite_smul] using hf.sum

lemma amp_mul (hf : Rigid.MatrixUnits F) (X Y : Mat n) :
    Rigid.amplify F (X*Y) = Rigid.amplify F X * Rigid.amplify F Y := by
  have row (i j) : F i j * Rigid.amplify F Y = ∑ k, Y j k • F i k := by
    rw [Rigid.amplify,Finset.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [Finset.mul_sum,mul_smul_comm,hf.mul,if_true]
    · intro l _ h
      simp only [Finset.mul_sum,mul_smul_comm,hf.mul,if_neg h.symm,smul_zero,Finset.sum_const_zero]
  conv_rhs => lhs; rw [Rigid.amplify]
  simp only [Finset.sum_mul,smul_mul_assoc,row]
  simp only [Rigid.amplify,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def ampHom (hf : Rigid.MatrixUnits F) : Mat n →⋆ₐ[ℝ] B where
  toFun := Rigid.amplify F
  map_zero' := by simp [Rigid.amplify]
  map_one' := amp_one hf
  map_add' := by
    intro X Y
    simp only [Rigid.amplify,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_mul' := amp_mul hf
  map_star' := by
    intro X
    simp only [Rigid.amplify,Matrix.star_apply,star_trivial,star_sum,star_smul,hf.adj]
    exact Finset.sum_comm
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← amp_one hf]
    simp only [Rigid.amplify,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

lemma ampHom_apply (hf : Rigid.MatrixUnits F) (X : Mat n) : ampHom hf X = Rigid.amplify F X := rfl

lemma base_sum (hf : Rigid.MatrixUnits F) :
    ∑ i, base F (Band.sPhys n i) = (2+2/size n) • (1 : B) := by
  simp only [base,← ampHom_apply hf,← Finset.smul_sum,Finset.sum_add_distrib,← map_sum,
    Band.sPhys_sum,map_smul,map_one,Band.bPhys]
  rw [Fin.sum_univ_four]
  module

lemma base_proj (hf : Rigid.MatrixUnits F) (i : Fin 4) :
    IsStarProjection (base F (Band.sPhys n i)) := by
  let X : Mat n := Band.sPhys n i
  have hx : star X = X := by
    ext j k
    rw [Matrix.star_apply,star_trivial]
    exact congrArg (fun M : Mat n => M j k) (Band.sPhys_symm n i)
  have he : ampHom hf X * ampHom hf X = 1 := by
    rw [← map_mul,show X*X=1 from Band.sPhys_sq n i,map_one]
  change IsStarProjection ((1/2:ℝ) • (1 + ampHom hf X))
  constructor
  · unfold IsIdempotentElem
    simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,he]
    module
  · simp only [IsSelfAdjoint,star_smul,star_trivial,star_add,star_one,←map_star,hx]

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
