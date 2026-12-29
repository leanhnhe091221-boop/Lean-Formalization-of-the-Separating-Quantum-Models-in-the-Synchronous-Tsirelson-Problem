import SynchronousBinary.Tsirelson.RigidParameters
import SynchronousBinary.Tsirelson.BandHessian

/-! Computing the retained diagonal coefficient from (9.8), with the
opposite off-diagonal coefficient subtracted as in (9.6). The resulting
strict signs persist on every continuous branch through this point. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Threshold.Physical Filter Topology
variable {m : ℕ} {p : Weights m} {j : Fin 8 → ℕ}

def siteDiff (i : Site m) : Mat m := Matrix.single i i 1 - Matrix.single 0 0 1

lemma chainP_zero (X : Mat m) : Band.chainP X 0 0 = 0 := by
  have h : Finset.Iio (0:Site m) = ∅ := by
    ext l
    simp only [Finset.mem_Iio,Finset.notMem_empty,Fin.lt_def,Fin.val_zero,Nat.not_lt_zero]
  simp [Band.chainP,h]

lemma chainP_site (i : Site m) (hi : i ≠ 0) :
    Band.chainP (siteDiff i) i i = if i.val % 2 = 0 then 1 else 0 := by
  have h₀ : 0 < i := by
    simp only [Fin.lt_def,Fin.val_zero]
    exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have h (s : Finset (Site m)) :
      ∑ k ∈ s, siteDiff i k k = (if i ∈ s then 1 else 0) - (if (0:Site m) ∈ s then 1 else 0) := by
    simp only [siteDiff,Matrix.sub_apply,Matrix.single_apply,and_self,Finset.sum_sub_distrib,
      Finset.sum_ite_eq]
  simp only [Band.chainP,diagonal_apply_eq,h,Finset.mem_Iic,Finset.mem_Iio,h₀,h₀.le,le_refl,
    lt_self_iff_false,if_true,if_false,sub_self,zero_sub,neg_neg]
  split_ifs <;> first | rfl | omega

/-- The evaluation of the diagonal part of the polarization on
`Eᵢᵢ - E₀₀`, followed by removal of the off-diagonal term. -/
theorem diagonalM_trace (p : Weights m) (i : Site m) (hi : i ≠ 0) :
    let X : Mat m := Matrix.single i i 1 - Matrix.single 0 0 1
    let P := Band.chainP X
    2 * trace (X * (P * p.A + p.A * P - (100:ℝ) • P)) - (2*p.x i + 2*p.x 0 - 200) =
      ∑ k ∈ Finset.range i.val, Word.edge p.a p.b 100 k := by
  let P := Band.chainP (siteDiff i)
  let T := P*p.A + p.A*P - (100:ℝ) • P
  have ht (k : Site m) : T k k = P k k*p.x k + p.x k*P k k - 100*P k k := by
    rw [show T=P*p.A+p.A*P-(100:ℝ) • P from rfl,p.A_eq,Matrix.sub_apply,Matrix.add_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  change 2*trace ((Matrix.single i i 1-Matrix.single 0 0 1)*T) - _ = _
  rw [sub_mul,trace_sub,trace_single_mul,trace_single_mul,ht,ht,
    show P 0 0=0 from chainP_zero _,show P i i=_ from chainP_site i hi,
    p.x_zero,p.x_site,Word.edge_sum,Word.site]
  split <;> ring

theorem diagonalM_selected (p : Weights m) (hj : Legal (dim m) j) (l : Fin 8) :
    let i := position hj l
    let X : Mat m := Matrix.single i i 1 - Matrix.single 0 0 1
    let P := Band.chainP X
    2 * trace (X * (P * p.A + p.A * P - (100:ℝ) • P)) - (2*p.x i + 2*p.x 0 - 200) =
      diagonalM p j l :=
  diagonalM_trace p _ (position_ne hj l)

theorem signed_limit {α : Type*} {f : Filter α} {z : α → Word.GapVector}
    {M : α → Word.GapArray} (ha : p.a ≤ 3) (hj : Legal (dim m) j)
    (hz : ∀ i, Tendsto (fun t => z t i) f (𝓝 (diagonalZ p j i)))
    (hM : ∀ i, Tendsto (fun t => M t i i) f (𝓝 (diagonalM p j i))) :
    ∀ᶠ t in f, Word.signedGaps (Word.limitingCoefficients (z t) (M t)) := by
  have h (i) := (hM i).div (hz i) (diagonalZ_pos ha hj i).ne'
  exact Word.signedGaps.eventually (diagonal_signed ha hj) (fun i => (h i).add (h 7))

theorem signed_extension {α : Type*} [TopologicalSpace α] {t : α}
    {z : α → Word.GapVector} {M : α → Word.GapArray}
    (ha : p.a ≤ 3) (hj : Legal (dim m) j)
    (hz : ContinuousAt z t) (hM : ContinuousAt M t)
    (ez : ∀ i, z t i = diagonalZ p j i) (eM : ∀ i, M t i i = diagonalM p j i) :
    ∀ᶠ u in 𝓝 t, Word.signedGaps (Word.limitingCoefficients (z u) (M u)) := by
  apply signed_limit ha hj
  · intro i; rw [←ez]; exact tendsto_pi_nhds.mp hz.tendsto i
  · intro i; rw [←eM]; exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM.tendsto i) i

end SynchronousBinary.Tsirelson.Rigid
