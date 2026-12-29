import SynchronousBinary.Tsirelson.WordShiftEnergy
import SynchronousBinary.Tsirelson.WordShiftScale
import SynchronousBinary.Tsirelson.WordShiftExtraction
import SynchronousBinary.Tsirelson.WordShiftCorner

/-! Proposition 9.1, from local spectral coordinates to the transfer
of the reduced score. The hypotheses on the local charts do not include
a comparison of values or any existence of a matrix competitor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter ScalarTrace
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000

variable {I A : Type*} [Fintype I] [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {c : I → ℝ}
  {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

omit [DecidableEq I] in
lemma source_support (F : Frame c H η A) (rp : 0 < r)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (i j : Option I) :
    F.P r i j * F.p = F.P r i j := by
  have hs := congrArg star (column_output F rp hr j)
  rw [star_mul, F.pp.isSelfAdjoint.star_eq] at hs
  rw [Frame.P, blocks, mul_assoc, hs]

omit [DecidableEq I] in
lemma source_optimal (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (F : Frame c H η A) (he : τ F.e = r) (rp : 0 < r) :
    shiftLinear τ c (F.P r) = optimum c H η r := by
  have hx := F.attains (r⁻¹ • τ) (fun x y => by simp only [LinearMap.smul_apply,cyc x y])
    (by rw [LinearMap.smul_apply,he,smul_eq_mul,inv_mul_cancel₀ rp.ne']) rp
  rw [smul_inv_smul₀ rp.ne'] at hx
  exact hx

theorem transfer_of_comparisons
    (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (F : Frame c H η A) (hu : τ F.p = 1) (he : τ F.e = r)
    (w : ℝ)
    (hc : ∀ i, 0 < c i) (sep : Separated c) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    {K : ShiftKernel (Option I)} (symm : ∀ i j k l, K i j k l = K k l i j)
    {t δ : ℕ → ℝ} {K' : ℕ → ShiftKernel (Option I)}
    {f : I → ℝ} {f' : ℕ → I → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (tp : ∀ n, 0 < t n)
    (hK : ∀ i j k l, Tendsto (fun n => K' n i j k l) atTop (𝓝 (K i j k l)))
    (hf : ∀ i, Tendsto (fun n => f' n i) atTop (𝓝 (f i)))
    (hd : Tendsto δ atTop (𝓝 0))
    (cmp : ∀ n, ∃ (D : MatrixState U) (Q : Matrix (Option I) (Option I) D.A),
      IsStarProjection Q ∧ (∑ i, Q i i) = (1-r) • (1:D.A) ∧
      2 * (shiftLinear D.real c Q - shiftLinear τ c (F.P r)) +
        t n * shiftSecond D.real (K' n) (f' n) Q ≤
        t n * (shiftSecond τ (K' n) (f' n) (F.P r) + 2 * (w+1) * δ n)) :
    ∃ C : MatrixState flatU, ∃ G : Frame c H η C.A, G.p = 1 ∧ C.real G.e = r ∧
      reduced C.real G r K f ≤ reduced τ F r K f := by
  choose C P hP hsP hle using cmp
  let b := shiftSecond τ K f (F.P r)
  let ε := fun n => shiftSecond τ (K' n) (f' n) (F.P r) + 2 * (w+1) * δ n - b
  have hlim : Tendsto (fun n => shiftSecond τ (K' n) (f' n) (F.P r)) atTop (𝓝 b) := by
    unfold b shiftSecond shiftLinear shiftQuadratic
    exact (tendsto_finsetSum _ fun i _ => (hf i).mul_const _).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
          (hK i j k l).mul_const _)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,sub_self] using
      (hlim.add (hd.const_mul (2*(w+1)))).sub_const b
  obtain ⟨Q,hQ,hsQ,eq,le,_⟩ := minimizing_limit C c hc H η r hH hr rp P hP hsP
    (b:=b) ht tp hK hf hε (by
      filter_upwards with n
      rw [← source_optimal τ cyc F he rp, show b + ε n = _ from add_sub_cancel _ _]
      exact hle n)
  obtain ⟨G,hp',he',_,hsec⟩ := extract_minimizer (limit C) hc hH hη hr rp K symm f sep Q hQ hsQ eq
  refine ⟨limit C,G,hp',he',?_⟩
  unfold b at le
  rw [hsec, second_reduced τ cyc F hu hr rp K symm f sep F.levelEnergy
    (F.levelEnergy_commutes r)] at le
  exact le_of_add_le_add_left le

theorem transfer_of_coordinates (hE : E 5)
    (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (F : Frame c H η A) (hu : τ F.p = 1) (he : τ F.e = r)
    {w : ℝ} (hw : 0 ≤ w) (hb : ∀ x, |τ x| ≤ w * ‖x‖)
    (hc : ∀ i, 0 < c i) (sep : Separated c) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    {K : ShiftKernel (Option I)} (symm : ∀ i j k l, K i j k l = K k l i j)
    {t μ δ : ℕ → ℝ} {K' : ℕ → ShiftKernel (Option I)}
    {f : I → ℝ} {f' : ℕ → I → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (tp : ∀ n, 0 < t n)
    (hK : ∀ i j k l, Tendsto (fun n => K' n i j k l) atTop (𝓝 (K i j k l)))
    (hf : ∀ i, Tendsto (fun n => f' n i) atTop (𝓝 (f i)))
    (hd : Tendsto δ atTop (𝓝 0))
    (coord : ∀ n, CoordinateData τ F.p (F.P r) c (1-r) (t n) (μ n) (δ n) (K' n) (f' n)) :
    ∃ C : MatrixState flatU, ∃ G : Frame c H η C.A, G.p = 1 ∧ C.real G.e = r ∧
      reduced C.real G r K f ≤ reduced τ F r K f := by
  obtain ⟨hp,hs⟩ := F.lift rp hr
  apply transfer_of_comparisons τ cyc F hu he w hc sep hH hη hr rp symm ht tp hK hf hd
  intro n
  exact finite_comparison hE hw hb hu hp
    (fun i => source_support F rp hr i i) hs (tp n) (coord n)

end SynchronousBinary.Tsirelson.Word.Shift
