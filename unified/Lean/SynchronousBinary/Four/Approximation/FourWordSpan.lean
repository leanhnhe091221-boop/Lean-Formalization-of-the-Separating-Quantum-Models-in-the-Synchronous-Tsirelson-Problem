import SynchronousBinary.Shared.Correlations.WordFiltration
import SynchronousBinary.Four.Approximation.FourAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases

/-! Word-space estimates for the zero-central-sum quotient in Section 3.
The spans below are spans of evaluated words, not assumed growth bounds. -/
noncomputable section
namespace SynchronousBinary
namespace FourWordSpan

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def tail (x y z : A) : Fin 8 → A :=
  ![1, x, y, z, x*y, x*z, y*z, x*y*z]

def normalSpace (x y z : A) (n : ℕ) : Submodule K A :=
  Submodule.span K (Set.range fun t : Fin (n+1) × Fin (n+1) × Fin 8 =>
    (anticommutator x y)^t.1.val * (anticommutator x z)^t.2.1.val *
      tail x y z t.2.2)

theorem normal_mem (x y z : A) (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (i : Fin 8) :
    (anticommutator x y)^a * (anticommutator x z)^b * tail x y z i ∈
      normalSpace (K := K) x y z n := by
  exact Submodule.subset_span ⟨⟨⟨a, by omega⟩, ⟨b, by omega⟩, i⟩, rfl⟩

theorem normalSpace_mono (x y z : A) {m n : ℕ} (h : m ≤ n) :
    normalSpace (K := K) x y z m ≤ normalSpace x y z n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b,i⟩, rfl⟩
  exact normal_mem x y z n a b (by omega) (by omega) i

theorem central_coefficients (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) :
    (∀ g : Fin 3, Commute (![x,y,z] g) (anticommutator x y)) ∧
    (∀ g : Fin 3, Commute (![x,y,z] g) (anticommutator x z)) := by
  have hsum := three_anticommutators x y z hx hy hz hs
  constructor
  · intro g
    fin_cases g
    · exact anticommutator_commutes_left x y hx
    · exact anticommutator_commutes_right x y hy
    · exact anticommutator_commutes_third x y z hz hsum
  · intro g
    fin_cases g
    · exact anticommutator_commutes_left x z hx
    · have hp : anticommutator x z + anticommutator x y + anticommutator z y = 0 := by
        dsimp [anticommutator] at hsum ⊢
        linear_combination (norm := noncomm_ring) hsum
      exact anticommutator_commutes_third x z y hy hp
    · exact anticommutator_commutes_right x z hz

/-- Multiplication of each of the eight ordered tails by each generator.
This is the terminating word-ordering step, with the central coefficients
kept explicit rather than hidden in a finite-generation hypothesis. -/
theorem tail_action (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (g : Fin 3) (i : Fin 8) :
    (![x,y,z] g) * tail x y z i =
      !![x, 0, x*y, x*z, 0, 0, x*y*z, 0;
         y, anticommutator x y-x*y, 0, y*z,
         anticommutator x y*y, anticommutator x y*z-x*y*z,
         0, anticommutator x y*(y*z);
         z, anticommutator x z-x*z, -anticommutator x y-anticommutator x z-y*z, 0,
         x*y*z+anticommutator x y*x+anticommutator x z*x+anticommutator x z*y,
         anticommutator x z*z, -anticommutator x y*z-anticommutator x z*z,
         anticommutator x y*(x*z)+anticommutator x z*(x*z)+anticommutator x z*(y*z)] g i := by
  have hsum := three_anticommutators x y z hx hy hz hs
  have ha := (central_coefficients x y z hx hy hz hs).1 0
  have hb := (central_coefficients x y z hx hy hz hs).2 0
  change Commute x (anticommutator x y) at ha
  change Commute x (anticommutator x z) at hb
  have hyx : y*x = anticommutator x y-x*y := by
    dsimp [anticommutator]; noncomm_ring
  have hzx : z*x = anticommutator x z-x*z := by
    dsimp [anticommutator]; noncomm_ring
  have hzy : z*y = -anticommutator x y-anticommutator x z-y*z := by
    dsimp [anticommutator] at hsum ⊢
    linear_combination (norm := noncomm_ring) hsum
  have hyxy : y*(x*y) = anticommutator x y*y := by
    rw [← mul_assoc, hyx, sub_mul]
    simp only [mul_assoc, hy, mul_zero, sub_zero]
  have hyxz : y*(x*z) = anticommutator x y*z-x*y*z := by
    rw [← mul_assoc, hyx, sub_mul]
  have hzxy : z*(x*y) = x*y*z+anticommutator x y*x+
      anticommutator x z*x+anticommutator x z*y := by
    rw [← mul_assoc, hzx, sub_mul, mul_assoc x z y, hzy]
    simp only [mul_sub, mul_neg, ha.eq, hb.eq]
    noncomm_ring
  have hzxz : z*(x*z) = anticommutator x z*z := by
    rw [← mul_assoc, hzx, sub_mul]
    simp only [mul_assoc, hz, mul_zero, sub_zero]
  have hzyz : z*(y*z) = -anticommutator x y*z-anticommutator x z*z := by
    rw [← mul_assoc, hzy, sub_mul, sub_mul]
    simp only [mul_assoc, hz, mul_zero, sub_zero]
  fin_cases g <;> fin_cases i <;> simp [tail]
  all_goals first
    | rfl
    | exact hx
    | exact hy
    | exact hz
    | exact hyx
    | exact hzx
    | exact hzy
    | exact hyxy
    | exact hyxz
    | exact hzxy
    | exact hzxz
    | simpa only [neg_mul] using hzyz
    | solve | simp only [← mul_assoc, hx, hy, zero_mul]
    | solve | rw [← mul_assoc _ (x*y) z, hyxy]; simp only [mul_assoc]
    | solve | rw [← mul_assoc _ (x*y) z, hzxy]; noncomm_ring [hz]

theorem tail_action_mem (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (S : Submodule K A)
    (ht : ∀ i, tail x y z i ∈ S)
    (ha : ∀ i, anticommutator x y * tail x y z i ∈ S)
    (hb : ∀ i, anticommutator x z * tail x y z i ∈ S)
    (g : Fin 3) (i : Fin 8) : (![x,y,z] g) * tail x y z i ∈ S := by
  have h1 := ht 1; have h2 := ht 2; have h3 := ht 3
  have h4 := ht 4; have h5 := ht 5; have h6 := ht 6; have h7 := ht 7
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
  have a5 := ha 5; have a6 := ha 6
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b5 := hb 5; have b6 := hb 6
  dsimp [tail] at h1 h2 h3 h4 h5 h6 h7 a0 a1 a2 a3 a5 a6 b0 b1 b2 b3 b5 b6
  simp only [mul_one] at a0 b0
  rw [tail_action x y z hx hy hz hs]
  fin_cases g <;> fin_cases i <;> simp
  all_goals try solve_by_elim (maxDepth := 6)
    [Submodule.add_mem, Submodule.sub_mem, Submodule.neg_mem, Submodule.zero_mem]
  · exact S.sub_mem (S.sub_mem (S.neg_mem a0) b0) h6
  · exact S.add_mem (S.add_mem (S.add_mem h7 a1) b1) b2

theorem normalSpace_mul (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (n : ℕ) (g : Fin 3) {v : A}
    (hv : v ∈ normalSpace (K := K) x y z n) :
    (![x,y,z] g)*v ∈ normalSpace (K := K) x y z (n+1) := by
  let a := anticommutator x y
  let b := anticommutator x z
  obtain ⟨hca,hcb⟩ := central_coefficients x y z hx hy hz hs
  have hba : Commute b a := by
    exact ((hca 0).mul_left (hca 2)).add_left ((hca 2).mul_left (hca 0))
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨p,q,i⟩,rfl⟩ := hv
    let c := a^p.val*b^q.val
    let S := normalSpace (K := K) x y z (n+1)
    let T : Submodule K A := S.comap (LinearMap.mulLeft K c)
    have ht : ∀ j, tail x y z j ∈ T := by
      intro j
      exact normal_mem x y z (n+1) p.val q.val (by omega) (by omega) j
    have ha : ∀ j, a*tail x y z j ∈ T := by
      intro j
      change c*(a*tail x y z j) ∈ S
      have he : c*(a*tail x y z j) = a^(p.val+1)*b^q.val*tail x y z j := by
        dsimp [c]
        rw [mul_assoc, ← mul_assoc (b^q.val), (hba.pow_left q.val).eq]
        simp only [← mul_assoc, pow_succ]
      rw [he]
      exact normal_mem x y z (n+1) (p.val+1) q.val (by omega) (by omega) j
    have hb : ∀ j, b*tail x y z j ∈ T := by
      intro j
      change c*(b*tail x y z j) ∈ S
      have he : c*(b*tail x y z j) = a^p.val*b^(q.val+1)*tail x y z j := by
        simp only [c, pow_succ, mul_assoc]
      rw [he]
      exact normal_mem x y z (n+1) p.val (q.val+1) (by omega) (by omega) j
    have h := tail_action_mem x y z hx hy hz hs T ht ha hb g i
    have hc : Commute (![x,y,z] g) c :=
      ((hca g).pow_right p.val).mul_right ((hcb g).pow_right q.val)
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

theorem word_mem_normalSpace (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (w : List (Fin 3)) :
    wordValue ![x,y,z] w ∈ normalSpace (K := K) x y z w.length := by
  induction w with
  | nil => simpa [wordValue, tail] using normal_mem (K := K) x y z 0 0 0 le_rfl le_rfl 0
  | cons g w ih =>
    simpa [wordValue] using normalSpace_mul x y z hx hy hz hs w.length g ih

theorem wordSpace_le_normalSpace (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (n : ℕ) :
    wordSpace (K := K) ![x,y,z] n ≤ normalSpace x y z n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact normalSpace_mono x y z hw (word_mem_normalSpace x y z hx hy hz hs w)

set_option backward.isDefEq.respectTransparency false in
/-- A genuine polynomial dimension bound for the quotient by the central sum.
The slightly coarser constant avoids a generating-series argument. -/
theorem wordSpace_finrank_le (x y z : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) (n : ℕ) :
    Module.finrank K (wordSpace (K := K) ![x,y,z] n) ≤ 8*(n+1)^2 := by
  have : FiniteDimensional K (normalSpace (K := K) x y z n) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  apply (Submodule.finrank_mono (wordSpace_le_normalSpace x y z hx hy hz hs n)).trans
  have h := finrank_range_le_card (R := K) (fun t : Fin (n+1) × Fin (n+1) × Fin 8 =>
    (anticommutator x y)^t.1.val * (anticommutator x z)^t.2.1.val * tail x y z t.2.2)
  simpa [normalSpace, Set.finrank, Fintype.card_prod, pow_two, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] using h

/-- The fourth generator is eliminated in the quotient by the central sum.
This bound is for all four-letter words, including words containing the
eliminated generator. -/
theorem four_word_mem_normalSpace (x y z t : A)
    (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) (ht : t*t=0)
    (hs : x+y+z+t=0) (w : List (Fin 4)) :
    wordValue ![x,y,z,t] w ∈ normalSpace (K := K) x y z w.length := by
  have he : t = -(x+y+z) := eq_neg_of_add_eq_zero_right hs
  have hsq : (x+y+z)*(x+y+z)=0 := by simpa only [he, neg_mul_neg] using ht
  induction w with
  | nil => simpa [wordValue, tail] using normal_mem (K := K) x y z 0 0 0 le_rfl le_rfl 0
  | cons g w ih =>
    have h0 := normalSpace_mul x y z hx hy hz hsq w.length 0 ih
    have h1 := normalSpace_mul x y z hx hy hz hsq w.length 1 ih
    have h2 := normalSpace_mul x y z hx hy hz hsq w.length 2 ih
    fin_cases g
    · simpa [wordValue] using h0
    · simpa [wordValue] using h1
    · simpa [wordValue] using h2
    · simpa [wordValue, he, neg_mul, add_mul] using
        (normalSpace (K := K) x y z (w.length+1)).neg_mem
          ((normalSpace (K := K) x y z (w.length+1)).add_mem
            ((normalSpace (K := K) x y z (w.length+1)).add_mem h0 h1) h2)

set_option backward.isDefEq.respectTransparency false in
theorem four_wordSpace_finrank_le (x y z t : A)
    (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) (ht : t*t=0)
    (hs : x+y+z+t=0) (n : ℕ) :
    Module.finrank K (wordSpace (K := K) ![x,y,z,t] n) ≤ 8*(n+1)^2 := by
  have : FiniteDimensional K (normalSpace (K := K) x y z n) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hle : wordSpace (K := K) ![x,y,z,t] n ≤ normalSpace x y z n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact normalSpace_mono x y z hw (four_word_mem_normalSpace x y z t hx hy hz ht hs w)
  apply (Submodule.finrank_mono hle).trans
  have h := finrank_range_le_card (R := K) (fun u : Fin (n+1) × Fin (n+1) × Fin 8 =>
    (anticommutator x y)^u.1.val * (anticommutator x z)^u.2.1.val * tail x y z u.2.2)
  simpa [normalSpace, Set.finrank, Fintype.card_prod, pow_two, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] using h

end FourWordSpan
end SynchronousBinary
