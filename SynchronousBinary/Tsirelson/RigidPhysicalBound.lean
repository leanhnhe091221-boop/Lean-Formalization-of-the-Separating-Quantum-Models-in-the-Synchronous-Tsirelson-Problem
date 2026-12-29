import SynchronousBinary.Tsirelson.RigidRecoverUnits
import SynchronousBinary.Tsirelson.ContrastPhysical

/-! Uniform control of a whole physical algebra by the motions of its
four generating projections, in the normalized trace norm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open Reduction
universe u
variable {n : ℕ}
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def movement (τ : B →ₚ[ℂ] ℂ) (F G : Site n → Site n → B) :=
  ∑ i, ‖τ.toPreGNS (base F (Band.sPhys n i) - base G (Band.sPhys n i))‖

lemma move_term (τ : B →ₚ[ℂ] ℂ) (F G : Site n → Site n → B) (i : Fin 4) :
    ‖τ.toPreGNS (Rigid.amplify F (Band.sPhys n i) - Rigid.amplify G (Band.sPhys n i))‖ ≤
      2*movement τ F G := by
  have he (M : Mat n) : Rigid.amplify F M-Rigid.amplify G M =
      (2:ℝ) • (base F M - base G M) := by unfold base; module
  rw [he,norm_real_smul τ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun j => ‖τ.toPreGNS (base F (Band.sPhys n j) - base G (Band.sPhys n j))‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)) (by norm_num)

lemma Trial.q_recover (c : ℕ → Trial.{u}) (F G : ∀ k, Site n → Site n → (c k).A)
    (hf : ∀ k, Rigid.MatrixUnits (F k)) (hg : ∀ k, Rigid.MatrixUnits (G k))
    (hd : ∀ k, movement (c k).τ (F k) (G k) = (c k).η)
    (i j : Site n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k, ‖(c k).τ.toPreGNS (F k i j-G k i j)‖ ≤ K*(c k).η := by
  let E (i j : Site n) := bounded c (fun k => F k i j) (fun k => (hf k).norm_le i j)
  let H (i j : Site n) := bounded c (fun k => G k i j) (fun k => (hg k).norm_le i j)
  have he (l : Fin 4) :
      amplify (fun i j => q c (E i j)) (Band.sPhys n l) =
      amplify (fun i j => q c (H i j)) (Band.sPhys n l) := by
    rw [←q_block,←q_block]
    refine (q_eq c _ _).mpr ⟨2,by norm_num,fun k => ?_⟩
    change ‖(c k).τ.toPreGNS (atCoord c k (Rigid.amplify E (Band.sPhys n l))-
      atCoord c k (Rigid.amplify H (Band.sPhys n l)))‖ ≤ _
    rw [map_amplify,map_amplify,←hd]
    exact move_term (c k).τ (F k) (G k) l
  have hh := recover_units (q_units c E hf) (q_units c H hg) (caseII n) (he 0) (he 1) (he 2)
  exact (q_eq c (E i j) (H i j)).mp (congrFun (congrFun hh i) j)

theorem unit_bound (n : ℕ) (i j : Site n) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
      (τ : B →ₚ[ℂ] ℂ), Repairable τ → ∀ F G : Site n → Site n → B, Rigid.MatrixUnits F →
        Rigid.MatrixUnits G → ‖τ.toPreGNS (F i j-G i j)‖ ≤ C * movement τ F G := by
  by_contra! h
  choose B instB nonB ordB soB τ hτ F G hF hG hbad using fun k : ℕ => h (k:ℝ) (Nat.cast_nonneg k)
  let c (k : ℕ) : Trial.{u} := ⟨B k,τ k,hτ k,movement (τ k) (F k) (G k),
    Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  obtain ⟨K,_,hk⟩ := Trial.q_recover c F G hF hG (fun _ => rfl) i j
  obtain ⟨k,hlt⟩ := exists_nat_gt K
  exact (not_lt_of_ge ((hk k).trans (mul_le_mul_of_nonneg_right hlt.le (c k).pos))) (hbad k)

lemma two_frames_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
      (τ : B →ₚ[ℂ] ℂ), Repairable τ → ∀ F G : Site n → Site n → B, Rigid.MatrixUnits F →
        Rigid.MatrixUnits G → ∀ Y : Mat n,
        ‖τ.toPreGNS (Rigid.amplify F Y - Rigid.amplify G Y)‖ ≤
          C * (∑ i, ∑ j, |Y i j|) * movement τ F G := by
  choose K hk h using unit_bound.{u} n
  let C := 1 + ∑ i, ∑ j, K i j
  have hsum (i) : 0 ≤ ∑ j, K i j := Finset.sum_nonneg fun j _ => hk i j
  have hs := Finset.sum_nonneg (s:=Finset.univ) fun i _ => hsum i
  refine ⟨C,add_pos_of_pos_of_nonneg zero_lt_one hs,?_⟩
  intro B _ _ _ _ τ hτ F G hf hg Y
  have hm : 0 ≤ movement τ F G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have he (i j) : ‖τ.toPreGNS (F i j-G i j)‖ ≤ C * movement τ F G := by
    apply (h i j _ τ hτ F G hf hg).trans
    apply mul_le_mul_of_nonneg_right _ hm
    apply le_add_of_nonneg_of_le zero_le_one
    exact (Finset.single_le_sum (f:=K i) (fun j _ => hk i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, K i j) (fun i _ => hsum i) (Finset.mem_univ i))
  simp only [Rigid.amplify,← Finset.sum_sub_distrib,← smul_sub,map_sum,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [show Y i j • (F i j-G i j) = (Y i j:ℂ) • (F i j-G i j) by rw [Complex.coe_smul],
    map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)

omit [PartialOrder B] [StarOrderedRing B] in
lemma rotate_units {F : Site n → Site n → B} (hf : Rigid.MatrixUnits F)
    (W : B) (hi : star W*W=1) (hu : W*star W=1) :
    Rigid.MatrixUnits (fun i j => W*F i j*star W) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    rw [←mul_assoc,←mul_assoc,mul_assoc _ (star W),hi,mul_one,mul_assoc W,hf.mul]
    split <;> simp
  · intro i j
    rw [star_mul,star_star,star_mul,hf.adj,mul_assoc]
  · rw [←Finset.sum_mul,←Finset.mul_sum,hf.sum,mul_one,hu]

theorem physical_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
      (τ : B →ₚ[ℂ] ℂ), Repairable τ → ∀ F : Site n → Site n → B, Rigid.MatrixUnits F →
      ∀ W : B, star W*W=1 → W*star W=1 → ∀ Y : Mat n,
        ‖τ.toPreGNS (W*Rigid.amplify F Y*star W - Rigid.amplify F Y)‖ ≤
          C * (∑ i, ∑ j, |Y i j|) *
          ∑ l, ‖τ.toPreGNS (W*base F (Band.sPhys n l)*star W - base F (Band.sPhys n l))‖ := by
  obtain ⟨C,hC,h⟩ := two_frames_bound.{u} n
  refine ⟨C,hC,?_⟩
  intro B _ _ _ _ τ hτ F hf W hi hu Y
  let G (i j) := W * F i j * star W
  have hg : Rigid.MatrixUnits G := rotate_units hf W hi hu
  have e (M : Mat n) : W*Rigid.amplify F M*star W = Rigid.amplify G M :=
    amplify_conjugate (fun _ _ => rfl) M
  have e' (M : Mat n) : W*base F M*star W = base G M := by
    rw [base,base,mul_smul_comm,mul_add,mul_one,smul_mul_assoc,add_mul,hu,e]
  simp only [e,e']
  exact h _ τ hτ G F hg hf Y

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
