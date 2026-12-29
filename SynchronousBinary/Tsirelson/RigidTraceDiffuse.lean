import SynchronousBinary.Tsirelson.RigidTracePolar
import SynchronousBinary.DiffuseProjectionTraceRange

/-! The canonical block in a diffuse finite factor. We cut out the diagonal
projections by the trace-range theorem and identify their corners. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open VonNeumannOrder VonNeumannProjection VonNeumannFactor Reduction
universe u
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

lemma diffuse_cut (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hdiff : Diffuse M) (hnormal : NormalOnProjections M τ) (hone : τ 1 = 1)
    (s : Finset (Site n)) :
    ∃ P : Site n → M.toStarSubalgebra, OrthogonalOn s P ∧
      (∀ i ∈ s, (τ (P i)).re = 1/size n) ∧
      IsStarProjection (∑ i ∈ s, P i) ∧ (τ (∑ i ∈ s, P i)).re = s.card / size n := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,?_,?_,?_,?_⟩
    · simp [OrthogonalOn]
    · simp
    · rw [Finset.sum_empty]; exact IsStarProjection.zero _
    · simp
  | @insert i s hi ih =>
    obtain ⟨P,hP,htr,hs,he⟩ := ih
    have hle : 1/size n ≤ (τ (1-∑ j ∈ s, P j)).re := by
      rw [map_sub,Complex.sub_re,hone,Complex.one_re,he,le_sub_comm,← sub_nonneg]
      have hc : (s.card : ℝ) + 1 ≤ size n := by
        have ht := Finset.card_le_univ (insert i s)
        rw [Finset.card_insert_of_notMem hi,Fintype.card_fin] at ht
        unfold size
        exact_mod_cast ht
      have ha : ((s.card:ℝ)+1)/size n ≤ 1 := (div_le_one (size_pos n)).mpr hc
      rw [add_div] at ha
      linarith
    obtain ⟨Q,hQ,hq,ht⟩ := exists_subprojection_trace M τ hdiff hnormal _ hs.one_sub
      (1/size n) (div_nonneg zero_le_one (size_pos n).le) hle
    have hr := (hQ.le_iff_mul_eq_right hs.one_sub).mp hq
    have ho (j : Site n) (hj : j ∈ s) : P j * Q = 0 := by
      calc
        _ = P j * ((1-∑ k ∈ s, P k)*Q) := by rw [hr]
        _ = 0 := by rw [←mul_assoc,hP.left j hj,zero_mul]
    refine ⟨Function.update P i Q,hP.insert hi hQ ho,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction)]
        exact htr j h
    · have hf : (∑ j ∈ insert i s, Function.update P i Q j) = (∑ j ∈ s, P j) + Q := by
        rw [Finset.sum_insert hi,Function.update_self,add_comm]
        congr 1
        exact Finset.sum_congr rfl (fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _)
      rw [hf]
      refine ⟨hs.add hQ ?_,?_⟩
      · rw [sub_mul,one_mul] at hr
        exact (sub_eq_self.mp hr)
      · rw [map_add,Complex.add_re,he,ht,Finset.card_insert_of_notMem hi,
          Nat.cast_add,Nat.cast_one,add_div]

theorem diffuse_units (n : ℕ) (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hdiff : Diffuse M)
    (hnormal : NormalOnProjections M τ) (hone : τ 1=1) :
    ∃ F : Site n → Site n → M.toStarSubalgebra, Rigid.MatrixUnits F := by
  obtain ⟨P,hP,ht,hs,he⟩ := diffuse_cut (n:=n) M τ hdiff hnormal hone Finset.univ
  have hsum : ∑ i, P i = 1 := by
    rw [Finset.card_univ,Fintype.card_fin,show ((2*n+1:ℕ):ℝ)=size n from rfl,
      div_self (size_pos n).ne'] at he
    apply Eq.symm
    apply sub_eq_zero.mp
    apply hfaith
    rw [hs.one_sub.isSelfAdjoint.star_eq,hs.one_sub.isIdempotentElem.eq,map_sub,
      hone,projection_trace_eq_real M τ _ hs,he,Complex.ofReal_one,sub_self]
  have hp (i) := hP.1 i (Finset.mem_univ _)
  have ht' (i) : τ (P i) = τ (P 0) := by
    rw [projection_trace_eq_real M τ _ (hp i),projection_trace_eq_real M τ _ (hp 0),
      ht i (Finset.mem_univ _),ht 0 (Finset.mem_univ _)]
  choose J hj hk hl using fun i => equal_trace_projection_equivalence M hfactor τ htr hfaith
    _ _ (hp i) (hp 0) (ht' i)
  refine ⟨_,units_of_cols P J hP hsum (fun i => ⟨hj i,?_,?_,hk i⟩)⟩
  · rw [←hj i,hl i]
  · rw [←hk i,mul_assoc,hl i]

/-- Lemma 7.3 in an arbitrary diffuse finite factor. -/
theorem diffuse_stability (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (M : VonNeumannAlgebra H), IsFactor M →
      ∀ τ : M.toStarSubalgebra →ₚ[ℂ] ℂ, (∀ a b, τ (a*b)=τ (b*a)) →
      (∀ a, τ (star a*a)=0 → a=0) → Diffuse M → NormalOnProjections M τ → τ 1=1 →
      ∃ F : Site n → Site n → M.toStarSubalgebra, Rigid.MatrixUnits F ∧
        ∀ p q r s : M.toStarSubalgebra, IsStarProjection p → IsStarProjection q →
          IsStarProjection r → IsStarProjection s →
          ∃ u : M.toStarSubalgebra, star u*u=1 ∧ u*star u=1 ∧
            distance τ F p q r s u ≤ C * η n τ p q r s := by
  obtain ⟨C,hC,h⟩ := repair_bound.{u} n
  refine ⟨C,hC,?_⟩
  intro H _ _ _ M hf τ ht ha hd hn ho
  have : Nontrivial M.toStarSubalgebra := ⟨0,1,by
    intro he; rw [← he,map_zero] at ho; exact zero_ne_one ho⟩
  obtain ⟨F,hF⟩ := diffuse_units n M hf τ ht ha hd hn ho
  exact ⟨F,hF,h _ τ (repairable_factor M hf τ ht ha) F hF⟩

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
