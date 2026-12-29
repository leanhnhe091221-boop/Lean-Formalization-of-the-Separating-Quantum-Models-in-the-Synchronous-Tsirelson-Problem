import SynchronousBinary.Tsirelson.TiltDimension

/-! Every condition used to exclude finite models is determined by the
observed binary table. The comparison works between different joint spaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Tilt
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def fstQ : Bool → Fin 4 | false => 0 | true => 2
def sndQ : Bool → Fin 4 | false => 1 | true => 3

abbrev aOp (E : Fin 4 → Op H) (i : Bool) := reflect (E (fstQ i))
abbrev uOp (E : Fin 4 → Op H) (i : Bool) := reflect (E (sndQ i))
abbrev zOp (F : Fin 4 → Op H) (i : Bool) :=
  plus (reflect (F (fstQ i))) (reflect (F (sndQ i)))
abbrev wOp (F : Fin 4 → Op H) (i : Bool) :=
  minus (reflect (F (fstQ i))) (reflect (F (sndQ i)))

omit [CompleteSpace H] in
lemma reflect_comm {P R : Op H} (h : Commute P R) : Commute (reflect P) (reflect R) := by
  have hh : Commute P (reflect R) := (h.add_right h).sub_right (Commute.one_right _)
  exact (hh.add_left hh).sub_left (Commute.one_left _)

theorem standard (E F : Fin 4 → Op H)
    (he : ∀ i, IsStarProjection (E i)) (hf : ∀ j, IsStarProjection (F j))
    (hc : ∀ i j, Commute (E i) (F j)) :
    PairTest (aOp E) (uOp E) (zOp F) (wOp F) := by
  have h (i j) := reflect_comm (hc i j)
  constructor
  · intro i
    exact of_signs (reflect_sign (he _)) (reflect_sign (he _))
      (reflect_sign (hf _)) (reflect_sign (hf _)) (h _ _) (h _ _) (h _ _) (h _ _)
  · intro i j
    have hz (k) : Commute (reflect (E k)) (zOp F j) :=
      ((h k _).add_right (h k _)).smul_right _
    have hw (k) : Commute (reflect (E k)) (wOp F j) :=
      ((h k _).sub_right (h k _)).smul_right _
    exact ⟨hz _,hw _,hz _,hw _⟩

theorem transfer {E F : Fin 4 → Op H} {P R : Fin 4 → Op K}
    (t : PairTest (aOp E) (uOp E) (zOp F) (wOp F))
    (t' : PairTest (aOp P) (uOp P) (zOp R) (wOp R))
    {x : H} {y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : table E F x = table P R y)
    (s : Success (aOp E) (uOp E) (zOp F) (wOp F) x) :
    Success (aOp P) (uOp P) (zOp R) (wOp R) y := by
  have hA (i) : eval x (E i) = eval y (P i) := by
    rw [eval_eq,eval_eq,← alice_table E F x i 0,he,alice_table]
  have hB (j) : eval x (F j) = eval y (R j) := by
    rw [eval_eq,eval_eq,← bob_table E F x 0 j,he,bob_table]
  have hAB (i j) : eval x (E i * F j) = eval y (P i * R j) :=
    congrArg (fun p : Table (Fin 4) => p i j true true) he
  have h₁ (i) : eval x (reflect (E i)) = eval y (reflect (P i)) := by
    simp only [reflect,map_sub,map_add,hA,eval_one hx,eval_one hy]
  have h₂ (j) : eval x (reflect (F j)) = eval y (reflect (R j)) := by
    simp only [reflect,map_sub,map_add,hB,eval_one hx,eval_one hy]
  have h₃ (i j) : eval x (reflect (E i) * reflect (F j)) =
      eval y (reflect (P i) * reflect (R j)) := by
    simp only [reflect,mul_sub,sub_mul,mul_add,add_mul,one_mul,mul_one,
      map_add,map_sub,hA,hB,hAB,eval_one hx,eval_one hy]
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · apply ((t'.test i).perfect_iff hy).mpr
    simpa only [aOp,uOp,zOp,wOp,plus,minus,mul_smul_comm,mul_sub,mul_add,
      map_smul,map_add,map_sub,h₂,h₃] using ((t.test i).perfect_iff hx).mp (s.1 i)
  · simpa only [aOp,zOp,plus,sub_mul,mul_sub,one_mul,mul_one,mul_smul_comm,mul_add,
      map_smul,map_add,map_sub,h₁,h₂,h₃,eval_one hx,eval_one hy] using s.2.1 i
  · simpa only [aOp,map_add,h₁] using s.2.2

theorem not_finite (E F : Fin 4 → Op H) (x : H)
    (he : ∀ i, IsStarProjection (E i)) (hf : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j)) (hx : ‖x‖ = 1)
    (s : Success (aOp E) (uOp E) (zOp F) (wOp F) x) :
    table E F x ∉ Q (Fin 4) := by
  rintro ⟨d,e,_,_,A,B,y,ha,hb,hy,h⟩
  obtain ⟨P,R,hp,hr,comm,eq⟩ := tensor_commuting_realization A B y ha hb
  have t := standard E F he hf hc
  have t' := standard P R hp hr comm
  exact impossible t' (transfer t t' hx hy (eq.trans h).symm s)

end Tilt
end SynchronousBinary.Tsirelson.Binary
