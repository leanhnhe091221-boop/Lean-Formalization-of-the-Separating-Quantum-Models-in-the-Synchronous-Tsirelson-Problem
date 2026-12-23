import SynchronousBinary.Four.Approximation.FourWordSpan
import Mathlib.Tactic

/-! Degree-preserving normal forms for the zero-central-sum algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourWordSpan
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def tailDegree : Fin 8 → ℕ := ![0,1,1,1,2,2,2,3]

def tailCount (k : ℕ) (i : Fin 8) : ℕ :=
  if tailDegree i ≤ k ∧ (k-tailDegree i)%2 = 0 then (k-tailDegree i)/2+1 else 0

abbrev DegreeIndex (k : ℕ) := (i : Fin 8) × Fin (tailCount k i)

theorem degreeIndex_card (k : ℕ) : Fintype.card (DegreeIndex k) = 2*k+1 := by
  simp [DegreeIndex, tailCount, tailDegree, Fin.sum_univ_succ]
  split_ifs <;> omega

def degreeNormalSpace (x y z : A) (k : ℕ) : Submodule K A :=
  Submodule.span K (Set.range fun t : DegreeIndex k =>
    (anticommutator x y)^t.2.val *
      (anticommutator x z)^((k-tailDegree t.1)/2-t.2.val) * tail x y z t.1)

theorem degreeNormal_mem (x y z : A) (k a b : ℕ) (i : Fin 8)
    (h : 2*(a+b)+tailDegree i=k) :
    (anticommutator x y)^a * (anticommutator x z)^b * tail x y z i ∈
      degreeNormalSpace (K := K) x y z k := by
  have ha : a < tailCount k i := by
    unfold tailCount
    split_ifs <;> omega
  refine Submodule.subset_span ⟨⟨i,⟨a,ha⟩⟩,?_⟩
  dsimp
  rw [show (k-tailDegree i)/2-a=b by omega]

theorem tail_action_degree_mem (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (S : Submodule K A) (g : Fin 3) (i : Fin 8)
    (ht : ∀ j, tailDegree j = tailDegree i+1 → tail x y z j ∈ S)
    (ha : ∀ j, tailDegree j+2 = tailDegree i+1 → anticommutator x y * tail x y z j ∈ S)
    (hb : ∀ j, tailDegree j+2 = tailDegree i+1 → anticommutator x z * tail x y z j ∈ S) :
    (![x,y,z] g) * tail x y z i ∈ S := by
  have t0 := ht 0; have t1 := ht 1; have t2 := ht 2; have t3 := ht 3
  have t4 := ht 4; have t5 := ht 5; have t6 := ht 6; have t7 := ht 7
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
  have a4 := ha 4; have a5 := ha 5; have a6 := ha 6; have a7 := ha 7
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  rw [tail_action x y z hx hy hz hs]
  fin_cases g <;> fin_cases i <;>
    simp [tailDegree, tail] at t0 t1 t2 t3 t4 t5 t6 t7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  all_goals solve_by_elim (maxDepth := 8)
    [Submodule.add_mem, Submodule.sub_mem, Submodule.neg_mem, Submodule.zero_mem]

theorem degreeNormalSpace_mul (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (k : ℕ) (g : Fin 3) {v : A}
    (hv : v ∈ degreeNormalSpace (K := K) x y z k) :
    (![x,y,z] g)*v ∈ degreeNormalSpace (K := K) x y z (k+1) := by
  let a := anticommutator x y
  let b := anticommutator x z
  obtain ⟨hca,hcb⟩ := central_coefficients x y z hx hy hz hs
  have hba : Commute b a := by
    exact ((hca 0).mul_left (hca 2)).add_left ((hca 2).mul_left (hca 0))
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨i,p⟩,rfl⟩ := hv
    let q := (k-tailDegree i)/2-p.val
    have hd : 2*(p.val+q)+tailDegree i=k := by
      have hp := p.isLt
      unfold tailCount at hp
      dsimp [q]
      split_ifs at hp <;> omega
    let c := a^p.val*b^q
    let S := degreeNormalSpace (K := K) x y z (k+1)
    let T : Submodule K A := S.comap (LinearMap.mulLeft K c)
    have ht : ∀ j, tailDegree j = tailDegree i+1 → tail x y z j ∈ T := by
      intro j hj
      exact degreeNormal_mem x y z (k+1) p.val q j (by omega)
    have ha : ∀ j, tailDegree j+2 = tailDegree i+1 → a*tail x y z j ∈ T := by
      intro j hj
      change c*(a*tail x y z j) ∈ S
      have he : c*(a*tail x y z j) = a^(p.val+1)*b^q*tail x y z j := by
        dsimp [c]
        rw [mul_assoc, ← mul_assoc (b^q), (hba.pow_left q).eq]
        simp only [← mul_assoc, pow_succ]
      rw [he]
      exact degreeNormal_mem x y z (k+1) (p.val+1) q j (by omega)
    have hb : ∀ j, tailDegree j+2 = tailDegree i+1 → b*tail x y z j ∈ T := by
      intro j hj
      change c*(b*tail x y z j) ∈ S
      have he : c*(b*tail x y z j) = a^p.val*b^(q+1)*tail x y z j := by
        simp only [c, pow_succ, mul_assoc]
      rw [he]
      exact degreeNormal_mem x y z (k+1) p.val (q+1) j (by omega)
    have h := tail_action_degree_mem x y z hx hy hz hs T g i ht ha hb
    have hc : Commute (![x,y,z] g) c :=
      ((hca g).pow_right p.val).mul_right ((hcb g).pow_right q)
    change c*((![x,y,z] g)*tail x y z i) ∈ S at h
    change (![x,y,z] g)*(c*tail x y z i) ∈ S
    rwa [← mul_assoc, hc.eq, mul_assoc]
  | zero => simp
  | add v w _ _ hv hw =>
    rw [mul_add]
    exact Submodule.add_mem _ hv hw
  | smul r v _ hv =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hv

instance degreeNormalSpace_finiteDimensional (x y z : A) (k : ℕ) :
    FiniteDimensional K (degreeNormalSpace (K := K) x y z k) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem degreeNormalSpace_finrank_le (x y z : A) (k : ℕ) :
    Module.finrank K (degreeNormalSpace (K := K) x y z k) ≤ 2*k+1 := by
  have h := finrank_range_le_card (R := K) (fun t : DegreeIndex k =>
    (anticommutator x y)^t.2.val *
      (anticommutator x z)^((k-tailDegree t.1)/2-t.2.val) * tail x y z t.1)
  simpa only [degreeNormalSpace, Set.finrank, degreeIndex_card] using h

theorem four_word_mem_degreeNormalSpace (x y z t : A)
    (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) (ht : t*t=0)
    (hs : x+y+z+t=0) (w : List (Fin 4)) :
    wordValue ![x,y,z,t] w ∈ degreeNormalSpace (K := K) x y z w.length := by
  have he : t = -(x+y+z) := eq_neg_of_add_eq_zero_right hs
  have hsq : (x+y+z)*(x+y+z)=0 := by simpa only [he, neg_mul_neg] using ht
  induction w with
  | nil =>
    simpa [wordValue, tail] using degreeNormal_mem (K := K) x y z 0 0 0 0 rfl
  | cons g w ih =>
    have h0 := degreeNormalSpace_mul x y z hx hy hz hsq w.length 0 ih
    have h1 := degreeNormalSpace_mul x y z hx hy hz hsq w.length 1 ih
    have h2 := degreeNormalSpace_mul x y z hx hy hz hsq w.length 2 ih
    fin_cases g
    · simpa [wordValue] using h0
    · simpa [wordValue] using h1
    · simpa [wordValue] using h2
    · simpa [wordValue, he, neg_mul, add_mul] using
        (degreeNormalSpace (K := K) x y z (w.length+1)).neg_mem
          ((degreeNormalSpace (K := K) x y z (w.length+1)).add_mem
            ((degreeNormalSpace (K := K) x y z (w.length+1)).add_mem h0 h1) h2)

end SynchronousBinary.FourWordSpan
