import SynchronousBinary.Six.Analysis.SixQuotientObstruction

/-! The strictly convex costs for two ordered lists. We construct the values of
the primitive by the trapezoidal rule on adjacent sites. No ordering on the label
type is assumed, and positivity of every off-diagonal cost is proved. -/
noncomputable section
namespace SynchronousBinary.Six

private theorem ordered_lt {I : Type*} {a b : I → ℝ} (h : OrderedLists a b) {i j : I}
    (hij : a i < a j) : b i < b j := by
  have H := h j i (fun e => (ne_of_lt hij) (e ▸ rfl))
  exact sub_pos.mp (pos_of_mul_pos_right H (sub_pos.mpr hij).le)

private theorem cost_on_finite_set {I : Type*} (a b : I → ℝ) (h : OrderedLists a b) (s : Finset I) :
    ∃ v : I → ℝ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b j*(a i-a j) < v i-v j := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp⟩
    obtain ⟨k,hk,top⟩ := s.exists_max_image a hs
    let S := s.erase k
    have hS : S ⊂ s := Finset.erase_ssubset hk
    have ltK (i : I) (hi : i∈S) : a i < a k := by
      obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hi
      apply lt_of_le_of_ne (top i mem)
      intro eq
      simpa [eq] using h i k hne
    rcases S.eq_empty_or_nonempty with empty | non
    · refine ⟨0, fun i hi j hj neq => ?_⟩
      have one (x : I) (hx : x ∈ s) : x=k := by
        by_contra ne
        have : x ∈ S := Finset.mem_erase.mpr ⟨ne,hx⟩
        simp [empty] at this
      exact False.elim (neq ((one i hi).trans (one j hj).symm))
    obtain ⟨p, hP, maxP⟩ := S.exists_max_image a non
    obtain ⟨v,hv⟩ := ih S hS
    have old (i : I) (hi : i∈S) (j : I) (hj : j∈S) : b j*(a i-a j) ≤ v i-v j := by
      by_cases eq : i=j
      · simp [eq]
      · exact (hv i hi j hj eq).le
    let m := (b p+b k)/2
    have apk := ltK p hP
    have bpk := ordered_lt h apk
    have lstep : b p*(a k-a p) < m*(a k-a p) := mul_lt_mul_of_pos_right (by dsimp [m]; linarith) (sub_pos.mpr apk)
    have ustep : m*(a k-a p) < b k*(a k-a p) := mul_lt_mul_of_pos_right (by dsimp [m]; linarith) (sub_pos.mpr apk)
    have bp (i : I) (hi : i∈S) : b i ≤ b p := by
      rcases (maxP i hi).lt_or_eq with less | eq
      · exact (ordered_lt h less).le
      · by_cases same : i=p
        · simp [same]
        · exfalso; simpa [eq] using h i p same
    refine ⟨fun i => if i=k then v p+m*(a k-a p) else v i, fun i hi j hj ne => ?_⟩
    by_cases ik : i=k
    · subst i; have nj : j ≠ k := Ne.symm ne
      have js : j∈S := Finset.mem_erase.mpr ⟨nj,hj⟩
      simp only [ite_true,if_neg nj]
      nlinarith only [old p hP j js, lstep, mul_le_mul_of_nonneg_right (bp j js) (sub_pos.mpr apk).le]
    · have is : i∈S := Finset.mem_erase.mpr ⟨ik,hi⟩
      by_cases jk : j=k
      · subst j; simp only [if_neg ik,ite_true]
        nlinarith only [old i is p hP, ustep,
          mul_le_mul_of_nonneg_right bpk.le (sub_nonneg.mpr (maxP i is))]
      · simpa only [if_neg ik,if_neg jk] using hv i is j (Finset.mem_erase.mpr ⟨jk,hj⟩) ne

/-- The matrix of penalties differs from `(aᵢ-bⱼ)²` only by marginals,
while its symmetrization is the desired divided-difference denominator. -/
theorem exists_rotation_cost {I : Type*} [Fintype I] (a b : I → ℝ) (h : OrderedLists a b) :
    ∃ (c : Moments I) (l r : I → ℝ), (∀ i, c i i = 0) ∧ (∀ i j, i ≠ j → 0 < c i j) ∧
      (∀ i j, c i j+c j i = 2*((a i-a j)*(b i-b j))) ∧ ∀ i j, c i j = (a i-b j)^2 + l i + r j := by
  obtain ⟨v,hv⟩ := cost_on_finite_set a b h Finset.univ
  let c i j := 2*(v i-v j-b j*(a i-a j))
  refine ⟨c, fun i => 2*v i-(a i)^2, fun j => -2*v j+2*b j*a j-(b j)^2,
    fun i => by simp [c], fun i j ne => mul_pos (by norm_num) (sub_pos.mpr (hv i (by simp) j (by simp) ne)),
    fun i j => by dsimp [c]; ring, fun i j => by dsimp [c]; ring⟩

end SynchronousBinary.Six
