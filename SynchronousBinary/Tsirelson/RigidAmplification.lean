import SynchronousBinary.Tsirelson.RigidFrame

/-! Exact amplification and uniqueness for the admissible blocks of Lemma 7.1.
The assertion is phrased using unital matrix units in the ambient C⋆-algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid

variable {A : Type*} [CStarAlgebra A] {n : ℕ}

structure MatrixUnits (E : Site n → Site n → A) : Prop where
  mul : ∀ i j k l, E i j * E k l = if j=k then E i l else 0
  adj : ∀ i j, star (E i j) = E j i
  sum : ∑ i, E i i = 1

def amplify (E : Site n → Site n → A) (M : Mat n) : A :=
  ∑ i, ∑ j, M i j • E i j

def Amplification (p : Weights n) (S T U V : A) : Prop :=
  ∃ E : Site n → Site n → A, MatrixUnits E ∧
    S = amplify E p.first.S ∧ T = amplify E p.first.T ∧
    U = amplify E p.second.S ∧ V = amplify E p.second.T

lemma Columns.matrixUnits {P J : Site n → A} (c : Columns P J)
    {x : Site n → ℝ} {D : A} (r : Resolution x D P) :
    MatrixUnits (fun i j => J i * star (J j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    rw [← mul_assoc,mul_assoc (J i),c.gram r]
    split
    · rw [initial_support (c.proj 0) (c.ini i)]
    · rw [mul_zero,zero_mul]
  · intro i j
    rw [star_mul,star_star]
  · simp only [c.fin,r.sum]

lemma Represents.amplified {J : Site n → A} {S : A} {M : Mat n}
    (h : Represents J S M) (hs : IsSelfAdjoint M)
    (he : MatrixUnits (fun i j => J i * star (J j))) :
    S = amplify (fun i j => J i * star (J j)) M := by
  have symm (i j : Site n) : M i j = M j i := by
    rw [← Matrix.star_apply M j i |>.trans (star_trivial _),hs.star_eq]
  have hsum : ∑ i, J i * star (J i) = 1 := he.sum
  calc
    S = S * ∑ i, J i * star (J i) := by rw [hsum,mul_one]
    _ = ∑ i, ∑ j, M j i • (J j * star (J i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,h i,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc,symm i j]
    _ = _ := Finset.sum_comm

theorem amplification_of_spectrum (p : Weights n) (hend : p.w+p.sign*p.z ≠ 0)
    {S T U V : A} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hrel : (p.u • S + p.v • T) + (p.w • U + p.z • V) = p.b • (1 : A))
    (hspec : spectrum ℝ (p.u • S + p.v • T) = Set.range p.x) :
    Amplification p S T U V := by
  have hd : IsSelfAdjoint (p.u • S + p.v • T) := by
    simp only [IsSelfAdjoint,star_add,star_smul,star_trivial,hs.star_eq,ht.star_eq]
  obtain ⟨P,r⟩ := resolve hd p.x_injective hspec
  have hleft : Realizes p.first S T P := by
    refine ⟨r,hs,hS,hT,?_⟩
    rw [p.first.outer]
    change p.u + 1 * p.v ≠ 0
    rw [one_mul]
    exact (add_pos p.hu p.hv).ne'
  have hright : Realizes p.second U V P := by
    refine ⟨?_,hu,hU,hV,?_⟩
    · have hr := r.complement p.b
      rw [← hrel,add_sub_cancel_left] at hr
      exact hr
    · rw [p.second.outer]; exact hend
  obtain ⟨J,c,ha,hb⟩ := align_both p hleft hright
  have he := c.matrixUnits r
  obtain ⟨h₁,h₂⟩ := represent_pair hleft c ha
  obtain ⟨h₃,h₄⟩ := represent_pair hright c hb
  exact ⟨_,he,h₁.amplified p.first.S_selfAdjoint he,h₂.amplified p.first.T_selfAdjoint he,
    h₃.amplified p.second.S_selfAdjoint he,h₄.amplified p.second.T_selfAdjoint he⟩

variable [Nontrivial A]

theorem weighted_amplification (p : Weights n)
    (ha : NoSame (Ends p.u p.v) p.b) (hb : NoSame (Ends p.w p.z) p.b)
    (hc : Mixed (Ends p.u p.v) (Ends p.w p.z) (p.u+p.v) p.b n)
    (hend : p.w+p.sign*p.z ≠ 0)
    {S T U V : A} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hrel : (p.u • S + p.v • T) + (p.w • U + p.z • V) = p.b • (1 : A)) :
    Amplification p S T U V :=
  amplification_of_spectrum p hend hs ht hu hS hT hU hV hrel
    (weighted_spectrum p ha hb hc hs ht hu hv hS hT hU hV hrel)

theorem equal_amplification (n : ℕ) {S T U V : A}
    (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hrel : (S + T) + (U + V) = (4/size n) • (1 : A)) :
    Amplification (caseII n) S T U V := by
  apply amplification_of_spectrum (caseII n) _ hs ht hu hS hT hU hV
  · change (1:ℝ) • S + (1:ℝ) • T + ((1:ℝ) • U + (1:ℝ) • V) = _
    simpa only [one_smul] using! hrel
  · change spectrum ℝ ((1:ℝ) • S + (1:ℝ) • T) = Set.range (coord (n := n) (1+1) (4/size n))
    simpa only [one_smul,one_add_one_eq_two] using equal_spectrum n hs ht hu hv hS hT hU hV hrel
  · change (1:ℝ)+1*1 ≠ 0
    norm_num

end SynchronousBinary.Tsirelson.Rigid
