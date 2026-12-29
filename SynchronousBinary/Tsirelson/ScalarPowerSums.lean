import SynchronousBinary.Tsirelson.ScalarPowers

/-! ## Boundary column and the pure-power labels -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
namespace Pure
open Finset
variable {A I : Type*} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [DecidableEq I]
variable [Ring A] [StarRing A] [Algebra ℝ A] [Fintype I]
variable (F : Frame c H η A) (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)


omit [DecidableEq I] [Fintype I] [Fintype (Lower c H)] [Fintype (TopWord c H)] in
include top only in
lemma power_index (hH : 0 < H) :
    ∃ φ : TopWord c H → I, Function.Injective φ ∧
      (∀ i, i ∉ Set.range φ → p i = 0) ∧
      ∀ t, t.val = List.replicate (p (φ t)) (φ t) ∧ p (φ t) ≠ 0 := by
  choose φ hφ using fun t : TopWord c H => only t.val t.property
  have nz (t) : p (φ t) ≠ 0 := by
    intro z
    have h := t.property
    rw [hφ,z,List.replicate_zero,cost_nil] at h
    exact hH.ne h
  refine ⟨φ,?_,?_,fun t => ⟨hφ t,nz t⟩⟩
  · intro t u e
    exact Subtype.ext (by rw [hφ,hφ u,e])
  · intro i hi
    by_contra ne
    let t : TopWord c H := ⟨List.replicate (p i) i,by rw [cost_power,top _ ne]⟩
    have m : i ∈ t.val := List.mem_replicate.mpr ⟨ne,rfl⟩
    rw [hφ] at m
    exact hi ⟨t,(List.eq_of_mem_replicate m).symm⟩

omit [DecidableEq I] in
include top only in
lemma power_reindex (f : A → A) (z : f 0 = 0) :
    (∑ i, f (powerColumn F p i)) = ∑ t, f (F.U t) := by
  obtain ⟨φ,inj,nz,eq⟩ := power_index p top only F.hH
  symm
  refine Fintype.sum_of_injective φ inj _ _ (fun i h => ?_) (fun t => ?_)
  · rw [powerColumn,if_pos (nz i h),z]
  · rw [Frame.U,powerColumn,if_neg (eq t).2,(eq t).1]

omit [DecidableEq I] in
include top only in
theorem power_sums :
    let U := powerColumn F p
    let B := ∑ i, Y U i
    (∀ i, U i*B=U i) ∧ (∀ i, F.e*U i=U i) ∧ (∑ i, X U i) = η • F.e := by
  intro U B
  have eq : B = ∑ t : TopWord c H, F.V t.val * star (F.V t.val) := by
    simpa only [Frame.U,star_star,B,U,Y] using
      power_reindex F p top only (fun x => star x * x) (mul_zero _)
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold U powerColumn
    split_ifs with z
    · rw [zero_mul]
    let t : TopWord c H := ⟨List.replicate (p i) i,by rw [cost_power,top _ z]⟩
    rw [eq]
    change star (F.V t.val) * _ = star (F.V t.val)
    simpa only [star_mul,star_sum,star_star] using congrArg star (F.top_outer t)
  · intro i
    unfold U powerColumn
    split
    · exact mul_zero _
    · simpa only [star_mul,F.ep.isSelfAdjoint.star_eq] using
        congrArg star (F.right (List.replicate (p i) i))
  · exact (power_reindex F p top only (fun x => x * star x) (zero_mul _)).trans F.Q_trace

omit [DecidableEq I] in
include top only in
theorem power_projection :
    IsStarProjection (blocks (powerColumn F p)) ∧
      (∑ i, blocks (powerColumn F p) i i) = η • F.e := by
  obtain ⟨h,_,s⟩ := power_sums F p top only
  exact projection_of_column (powerColumn F p) _ _ _ h s rfl

end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
