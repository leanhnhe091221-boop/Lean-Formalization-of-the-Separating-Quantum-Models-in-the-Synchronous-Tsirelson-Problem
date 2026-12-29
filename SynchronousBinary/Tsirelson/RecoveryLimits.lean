import SynchronousBinary.Tsirelson.RecoverySpacing

/-! Section 6, identifying the copies. Both limits are taken on the same
subsequence. The second application of the squeeze lemma obtains the
little-o estimate needed for the singular coefficients. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}

def Replicated (L : Moments (Index m)) : Prop :=
  ∀ i j k l k' l', L (i,k) (j,l) = L (i,k') (j,l')

def RowBound (L : Moments (Index m)) : Prop :=
  ∀ u v w, u.1 = v.1 → (L u w - L v w)^2 ≤ 2 * deficit L u v

theorem rowBound_of_copies {M : Moments (Fin m)} {N : Moments (Index m)}
    (hn : MatrixPOVMApproximable N) (hd : ∀ u, (N - copies M) u u = 0) :
    RowBound (N - copies M) := by
  intro u v w heq
  have h := row_bound hn u v w
  have huv := matrixPOVMApproximable_symmetric hn u v
  have hu := hd u
  have hv := hd v
  simp only [deficit,Pi.sub_apply,copies,heq,ite_true] at hu hv ⊢
  rw [show N u w - M v.1 w.1 / (m : ℝ)^2 - (N v w - M v.1 w.1 / (m : ℝ)^2)
    = N u w - N v w by ring]
  linarith only [hu,hv,h,huv]

theorem gap_zero_ne (u v : Index m) (hne : u.1 ≠ v.1) : gap 0 u v ≠ 0 := by
  simp only [gap,zero_mul,add_zero,sub_ne_zero]
  intro he
  exact hne (Fin.ext (Nat.cast_injective he))

theorem crossSum_limit {δ : ℕ → ℝ} {L : ℕ → Moments (Index m)} {F : Moments (Index m)}
    (hd : Tendsto δ atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 F)) :
    Tendsto (fun n => crossSum (δ n) (L n)) atTop (𝓝 (crossSum 0 F)) := by
  unfold crossSum
  refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ?_
  by_cases he : u.1 = v.1
  · simp only [cross, if_pos he]
    exact tendsto_const_nhds
  simp only [cross,if_neg he]
  have ht : Tendsto (fun n => gap (δ n) u v) atTop (𝓝 (gap 0 u v)) :=
    tendsto_const_nhds.add (hd.mul_const _)
  exact (tendsto_const_nhds.div ht (gap_zero_ne u v he)).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL u) v)

/-- At zero spacing the contributions from every pair of distinct blocks
cancel by interchanging the copy indices. -/
theorem crossSum_cancel {F : Moments (Index m)} (h : Replicated F) :
    crossSum 0 F = 0 := by
  unfold crossSum
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he : (∑ k, ∑ l, cross 0 F (i,k) (j,l)) =
      -(∑ k, ∑ l, cross 0 F (i,k) (j,l)) := by
    apply Eq.trans (show (∑ k, ∑ l, cross 0 F (i,k) (j,l)) =
        ∑ k, ∑ l, cross 0 F (i,l) (j,k) from Finset.sum_comm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases e : i = j
    · simp [cross,e]
    · simp only [cross,if_neg e,gap,zero_mul,add_zero,h i j l k k l]
      ring
  linarith

private theorem deficit_bounds {L : Moments (Index m)} {δ : ℝ}
    (hp : 0 < δ) (hb : RowBound L)
    (hs : (∑ u, ∑ v, deficit L u v / δ) = crossSum δ L) (u v : Index m) :
    0 ≤ deficit L u v / δ ∧ deficit L u v / δ ≤ crossSum δ L := by
  have hn (x y : Index m) : 0 ≤ deficit L x y / δ := by
    apply div_nonneg _ hp.le
    by_cases e : x.1 = y.1
    · linarith [hb x y x e, sq_nonneg (L x x - L y x)]
    · simp [deficit,e]
  refine ⟨hn u v,?_⟩
  rw [← hs]
  exact (Finset.single_le_sum (s := Finset.univ) (f := fun y => deficit L u y / δ)
    (fun y _ => hn u y) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, deficit L x y / δ)
        (fun x _ => Finset.sum_nonneg fun y _ => hn x y) (Finset.mem_univ u))

/-- The order of the two zero limits in the identification argument matters:
we first prove that all rows in a block coincide, then divide by the spacing. -/
theorem identify_copies {δ : ℕ → ℝ} {L : ℕ → Moments (Index m)} {F : Moments (Index m)}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ n, 0 < δ n)
    (hL : Tendsto L atTop (𝓝 F))
    (hsym : ∀ n u v, L n u v = L n v u) (hb : ∀ n, RowBound (L n))
    (hs : ∀ n, (∑ u, ∑ v, deficit (L n) u v / δ n) = crossSum (δ n) (L n)) :
    Replicated F ∧ (∀ u v : Index m, u.1 = v.1 → F u v = 0) ∧
    ∀ u v : Index m, u.1 = v.1 → Tendsto (fun n => L n u v / δ n) atTop (𝓝 0) := by
  have hF (u v) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL u) v
  have hsymF (u v) : F u v = F v u :=
    tendsto_nhds_unique ((hF u v).congr' (Eventually.of_forall fun n => hsym n u v)) (hF v u)
  have ht := crossSum_limit hd hL
  have hbounds (n u v) := deficit_bounds (hp n) (hb n) (hs n) u v
  have hzero (u v : Index m) : Tendsto (fun n => deficit (L n) u v) atTop (𝓝 0) := by
    have ht' := hd.mul ht
    rw [zero_mul] at ht'
    apply squeeze_zero _ _ ht'
    · intro n
      simpa only [zero_mul] using (le_div_iff₀ (hp n)).mp (hbounds n u v).1
    · intro n
      rw [mul_comm]
      exact (div_le_iff₀ (hp n)).mp (hbounds n u v).2
  have row (u v w : Index m) (e : u.1 = v.1) : F u w = F v w := by
    have h := le_of_tendsto_of_tendsto'
      (((hF u w).sub (hF v w)).pow 2) ((hzero u v).const_mul 2)
      (fun n => hb n u v w e)
    nlinarith only [h]
  have block : Replicated F := by
    intro i j k l k' l'
    rw [row (i,k) (i,k') (j,l) rfl, hsymF (i,k') (j,l),
      row (j,l) (j,l') (i,k') rfl,hsymF (j,l') (i,k')]
  rw [crossSum_cancel block] at ht
  refine ⟨block, ?_, ?_⟩
  · intro u v e
    have h := hzero u v
    simp only [deficit,if_pos e] at h
    simpa using tendsto_nhds_unique (hF u v).neg h
  · intro u v e
    have h : Tendsto (fun n => deficit (L n) u v / δ n) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hbounds n u v).1) (fun n => (hbounds n u v).2) ht
    simpa only [deficit,if_pos e,neg_div,neg_neg,neg_zero] using h.neg

end SynchronousBinary.Tsirelson.Recovery
