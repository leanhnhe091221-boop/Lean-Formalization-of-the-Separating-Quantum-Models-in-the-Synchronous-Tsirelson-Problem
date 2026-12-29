import SynchronousBinary.Tsirelson.AffineRepair
import SynchronousBinary.Tsirelson.BinaryApproximation

/-! Proposition 7.5, quantitative part. The temporary values at the two omitted
labels are overwritten. No dilation or change of the state vector is used. -/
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
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {k : ℕ}

def pos (i : Fin (k+2)) : Fin (k+1) := ⟨min i.val k,by omega⟩

@[simp] lemma pos_left (i : Fin (k+1)) : pos (aList i) = i := by
  apply Fin.ext
  change min i.val k = i.val
  omega

@[simp] lemma pos_right (i : Fin (k+1)) : pos (bList i) = i := by
  unfold bList
  split
  · subst i
    apply Fin.ext
    change min (k+1) k = k
    omega
  exact pos_left _

lemma left_ne (i : Fin (k+1)) : aList i ≠ v k := by
  simp [aList,v]

lemma right_ne (i : Fin (k+1)) : bList i ≠ u k := by
  unfold bList u v
  split
  · exact (left_ne (Fin.last k)).symm
  · exact (Fin.castSucc_injective _).ne (by assumption)

lemma left_pos {i : Fin (k+2)} (h : i ≠ v k) : aList (pos i) = i := by
  have ha : i.val ≠ k+1 := fun e => h (Fin.ext e)
  apply Fin.ext
  change min i.val k = i.val
  omega

lemma right_pos {i : Fin (k+2)} (h : i ≠ u k) : bList (pos i) = i := by
  have ha : i.val ≠ k := fun e => h (Fin.ext e)
  unfold bList
  split
  · rename_i he
    have hm : min i.val k = k := congrArg Fin.val he
    apply Fin.ext
    change k+1 = i.val
    omega
  · rename_i he
    exact left_pos fun e => he (Fin.ext (show min i.val k = k by subst i; simp [v]))

lemma collect {m : Moments (Fin (k+2))} (r : NormalTracialRealization m)
    (E : Fin (k+1) → H →L[ℂ] H) (F : Fin (k+1) → K →L[ℂ] K) (ξ : Joint H K)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i)) (hx : ‖ξ‖ = 1)
    {ε : ℝ} (he : 0 ≤ ε)
    (hd : Close ε (spatialTable E F ξ) (splitTable (binaryTable m))) :
    Samples m ξ (fun i => onA K (E (pos i)) ξ) (fun j => onB H (F (pos j)) ξ) (u k) (v k) ε := by
  rw [spatial_eq] at hd
  refine ⟨he,fun i j => by rw [r.moments,r.moments,r.cyclic],?_,?_,?_⟩
  · intro i hi
    obtain ⟨h,h'⟩ := projected ((hE (pos i)).map (onA K)) hx
    refine ⟨h,h',?_⟩
    have e := (hd (pos i) 0).1
    rw [alice_table,show alice (splitTable (binaryTable m)) (pos i) 0 =
      alice (binaryTable m) (aList (pos i)) (bList 0) from rfl,
      binary_alice,left_pos hi] at e
    exact e
  · intro j hj
    obtain ⟨h,h'⟩ := projected ((hF (pos j)).map (onB H)) hx
    refine ⟨h,h',?_⟩
    have e := (hd 0 (pos j)).2.1
    rw [bob_table,show bob (splitTable (binaryTable m)) 0 (pos j) =
      bob (binaryTable m) (aList 0) (bList (pos j)) from rfl,
      binary_bob,right_pos hj] at e
    exact e
  · intro i j hi hj
    have e := (hd (pos i) (pos j)).2.2
    rw [table_joint (fun l => onA K (E l)) _ ξ (pos i) (pos j) ((hE _).map (onA K)),splitTable,left_pos hi,right_pos hj] at e
    exact e

lemma recovery_eq (c₀ : ℝ) (c : Fin (k+2) → ℝ) (ε : ℝ) :
    recoveryError c₀ c ε =
      gramError ε + (sideError c₀ c (v k) ε + sideError c₀ c (u k) ε) := by
  unfold recoveryError sideError
  ring

theorem extend_strategy {m : Moments (Fin (k+2))} (r : NormalTracialRealization m)
    (c₀ : ℝ) (c : Fin (k+2) → ℝ) (hu : c (u k) ≠ 0) (hv : c (v k) ≠ 0)
    (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0) :
    ExtensionBound (binaryTable m) c₀ c := by
  intro H K _ _ _ _ _ _ E F ξ hE hF hx ε he hd
  let P := fun i : Fin (k+2) => E (pos i)
  let R := fun i : Fin (k+2) => F (pos i)
  let L := fun i => onA K (P i)
  let T := fun i => onB H (R i)
  have h := collect r E F ξ hE hF hx he hd
  have hne : v k ≠ u k := (left_ne (Fin.last k)).symm
  obtain ⟨A,hA,ha,ea⟩ := repair_side r c₀ c hrel (u k) (v k) hne hv (onA K) P T
    (fun i => hE _) ((hF _).map (onB H)) (fun X => (across X _).symm) ξ hx h
  obtain ⟨B,hB,hb,eb⟩ := repair_side r c₀ c hrel (v k) (u k) hne.symm hu (onB H) R L
    (fun i => hF _) ((hE _).map (onA K)) (fun X => across _ X) ξ hx h.flip
  refine ⟨A,B,hA,hB,fun i => ?_,fun i => ?_,?_⟩
  · rw [ha _ (left_ne i)]
    simp [P]
  · rw [hb _ (right_ne i)]
    simp [R]
  rw [spatial_eq,recovery_eq]
  intro i j
  obtain ⟨z,hz,ez⟩ := ea i
  obtain ⟨w,hw,ew⟩ := eb j
  have hw' : Available (fun l => L l ξ) (fun l => T l ξ) (u k) (v k) j w := Or.symm hw
  have h0 := side_nonneg c₀ c (u k) ε
  have h1 := side_nonneg c₀ c (v k) ε
  rw [alice_table,bob_table,binary_alice,binary_bob,table_joint (fun l => onA K (A l)) _ ξ i j ((hA i).map (onA K))]
  refine ⟨?_,?_,?_⟩
  · change |dot ξ (onA K (A i) ξ) - m i i| ≤ _
    rw [dot_symm]
    exact (dot_change ez hx.le (by rw [dot_symm]; exact h.marginal hz)).trans
      (add_le_add le_rfl (le_add_of_nonneg_right h0))
  · change |dot ξ (onB H (B j) ξ) - m j j| ≤ _
    rw [dot_symm]
    exact (dot_change ew hx.le (by rw [dot_symm]; exact h.marginal hw')).trans
      (add_le_add le_rfl (le_add_of_nonneg_left h1))
  exact sample_perturbation ez ew (h.norm hz) (projected ((hB j).map (onB H)) hx).1
    (h.gram hz hw')

end SynchronousBinary.Tsirelson.Binary
