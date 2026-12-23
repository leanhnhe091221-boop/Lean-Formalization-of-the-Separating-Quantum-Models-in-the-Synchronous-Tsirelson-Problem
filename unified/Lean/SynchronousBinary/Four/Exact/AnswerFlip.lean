import SynchronousBinary.Four.Exact.Candidates
import SynchronousBinary.Shared.Traces.NormalTracialMomentModels
import Mathlib.Analysis.Convex.Extreme

/-!
# The answer changes at the start of Proposition 4.4

Use (2.1) to read off the new moments directly from the binary table.
These lemmas describe the affine operation on D(4). The maximizing-block
argument can equivalently change the answers on the operators themselves.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Set
open scoped ComplexOrder

/-- Exchange the two answers exactly at the questions with `s i = true`. -/
def flipMoments (s : Fin 4 → Bool) (m : Moment) : Moment :=
  fun i j => binaryTable m i j (!s i) (!s j)

lemma flip_diagonal (s : Fin 4 → Bool) (m : Moment) (i : Fin 4) :
    flipMoments s m i i = if s i then 1 - m i i else m i i := by
  cases hi : s i <;> simp [hi,flipMoments,binaryTable]

lemma flip_involutive (s : Fin 4 → Bool) : Function.Involutive (flipMoments s) := by
  intro m
  funext i j
  cases hi : s i <;> cases hj : s j <;> simp [flipMoments,binaryTable,hi,hj]
  ring

lemma flip_affine (s : Fin 4 → Bool) (m n : Moment) {a b : ℝ} (hab : a + b = 1) :
    flipMoments s (a • m + b • n) = a • flipMoments s m + b • flipMoments s n := by
  funext i j
  cases hi : s i <;> cases hj : s j <;>
    simp [flipMoments,binaryTable,hi,hj] <;> linarith

lemma flip_deviation (s : Fin 4 → Bool) (m : Moment) :
    deviation (flipMoments s m) = deviation m := by
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_diagonal]
  split <;> ring

private lemma flip_trace {A : Type*} [Ring A] (τ : A →+ ℝ) (hτ : τ 1 = 1)
    (P : Fin 4 → A) (hp : ∀ i, IsIdempotentElem (P i)) (s : Fin 4 → Bool) :
    flipMoments s (fun i j => τ (P i * P j)) =
      fun i j => τ ((if s i then 1 - P i else P i) * (if s j then 1 - P j else P j)) := by
  funext i j
  cases hi : s i <;> cases hj : s j <;>
    simp [flipMoments,binaryTable,hi,hj,sub_mul,mul_sub,map_sub,hτ,
      (hp i).eq,(hp j).eq]
  ring

private lemma flip_projections {A : Type*} [Ring A] [StarRing A] {P : Fin 4 → A}
    (hp : ∀ i, IsStarProjection (P i)) (s : Fin 4 → Bool) :
    ∀ i, IsStarProjection (if s i then 1 - P i else P i) := by
  intro i
  split
  · exact (hp i).one_sub
  · exact hp i

lemma RealizedAt.flip {m : Moment} {d : ℕ} (h : RealizedAt d m) (hd : 0 < d)
    (s : Fin 4 → Bool) : RealizedAt d (flipMoments s m) := by
  obtain ⟨P,hp,rfl⟩ := h
  exact ⟨_,flip_projections hp s, flip_trace (normalizedRealTrace d).toLinearMap.toAddMonoidHom
    (normalizedMatrixTrace d hd).normalized P (fun i => (hp i).isIdempotentElem) s⟩

theorem flip_normal {m : Moment} (hm : m ∈ normalTracialMomentSet (Fin 4))
    (s : Fin 4 → Bool) : flipMoments s m ∈ normalTracialMomentSet (Fin 4) := by
  obtain ⟨r⟩ := hm
  obtain ⟨A,hA,hO,hS,τ,P,h1,htr,hP,ht,_⟩ := normal_model_cstar_moments r
  let t := Complex.reAddGroupHom.comp τ.toLinearMap.toAddMonoidHom
  have he : m = (fun i j => t (P i * P j)) := funext fun i => funext (ht i)
  have hone : t 1 = 1 := by change (τ 1).re = 1; rw [h1]; rfl
  rw [he, flip_trace t hone P (fun i => (hP i).isIdempotentElem), normal_tracial_moment_set_eq]
  exact TracialWords.cstar_moments_mem τ h1 htr _ (flip_projections hP s)

theorem flip_extreme {m : Moment}
    (hm : m ∈ extremePoints ℝ (normalTracialMomentSet (Fin 4))) (s : Fin 4 → Bool) :
    flipMoments s m ∈ extremePoints ℝ (normalTracialMomentSet (Fin 4)) := by
  refine ⟨flip_normal hm.1 s, ?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,hxy⟩
  have he := congrArg (flipMoments s) hxy
  rw [flip_affine s x y hab, flip_involutive] at he
  have h := hm.2 (flip_normal hx s) (flip_normal hy s) ⟨a,b,ha,hb,hab,he⟩
  exact (flip_involutive s x).symm.trans (congrArg (flipMoments s) h)

/-- Off the half-marginal slice the answers may be chosen so that
the sum of the four marginals is strictly less than two. -/
theorem exists_flip_sum_lt_two {m : Moment} (hn : ∃ i, m i i ≠ 1 / 2) :
    ∃ s : Fin 4 → Bool, ∑ i, flipMoments s m i i < 2 := by
  let s (i : Fin 4) := decide (1 / 2 < m i i)
  refine ⟨s, ?_⟩
  have hle (i) (_ : i ∈ Finset.univ) : flipMoments s m i i ≤ 1 / 2 := by
    simp only [flip_diagonal,s,decide_eq_true_eq]
    split <;> linarith
  obtain ⟨i,hi⟩ := hn
  have hlt : flipMoments s m i i < 1 / 2 := by
    simp only [flip_diagonal,s,decide_eq_true_eq]
    split
    · linarith
    · exact lt_of_le_of_ne (by linarith) hi
  have h := Finset.sum_lt_sum hle ⟨i,Finset.mem_univ _,hlt⟩
  norm_num at h
  exact h

end SynchronousBinary.FourExact
