import SynchronousBinary.Tsirelson.WordShiftTest

/-! The form of Proposition 9.1 used in the pure-power reduction.
We normalize at the proper trial corner, polarize only after taking
the derivative, and recover any prescribed subset of linear prices. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter ScalarTrace
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {I : Type} [Fintype I] [DecidableEq I]
    {c f : I → ℝ} {K : ShiftKernel (Option I)} {κ H η r : ℝ}
    [Fintype (Lower c H)] [Fintype (TopWord c H)]

def Deformation (c : I → ℝ) (κ : ℝ) (K : ShiftKernel (Option I)) (S : Set I) :=
  ∀ N : Model, FaceModel N → ∀ P : Matrix (Option I) (Option I) N.A, Solution N κ P →
  ∀ g : I → ℝ, ∃ (f : I → ℝ) (t μ δ : ℕ → ℝ) (K' : ℕ → ShiftKernel (Option I))
      (f' : ℕ → I → ℝ), (∀ i ∈ S, f i = g i) ∧
    Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < t n) ∧
    (∀ i j k l, Tendsto (fun n => K' n i j k l) atTop (𝓝 (K i j k l))) ∧
    (∀ i, Tendsto (fun n => f' n i) atTop (𝓝 (f i))) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ n, LocalData N P c κ (t n) (μ n) (δ n) (K' n) (f' n)

omit [DecidableEq I] in
lemma pullback_score {N T : Model} {p : N.A} (V : CornerView N T p)
    (hp : IsStarProjection p) (ht : 0 < N.real p)
    (P : Matrix (Option I) (Option I) T.A) (Q : Matrix (Option I) (Option I) N.A)
    (hQ : ∀ i j, V.incl (P i j) = Q i j)
    (c f : I → ℝ) (K : ShiftKernel (Option I)) :
    shiftLinear T.real c P = shiftLinear ((N.real p)⁻¹ • N.real) c Q ∧
    shiftSecond T.real K f P = shiftSecond ((N.real p)⁻¹ • N.real) K f Q := by
  let τ := (N.real p)⁻¹ • N.real
  have h (x) : T.real x = τ (V.incl x) := by
    simp only [τ,LinearMap.smul_apply,smul_eq_mul,V.real_trace hp,inv_mul_cancel_left₀ ht.ne']
  simp only [shiftLinear,shiftSecond,shiftQuadratic,h,map_mul V.incl,hQ]
  exact ⟨rfl,rfl⟩

variable {S : Set I}

theorem face_transfer_affine (hc : ∀ i, 0 < c i) (sep : Separated c)
    (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (d : Deformation c (1-r) K S) :
    FaceTransfer FaceModel c H η r
      (cutX (shiftH (polar K)) (shiftN (polar K))) (cutY (shiftN (polar K))) S := by
  intro N hN F he ℓ
  have root : r * N.real F.p = N.real F.e := by
    rw [F.trace_mass N.real N.cyc,← mul_assoc,hr,one_mul]
  have hp : 0 < N.real F.p := pos_of_mul_pos_right (root.symm ▸ he) rp.le
  let τ := (N.real F.p)⁻¹ • N.real
  have cyc (x y) : τ (x*y) = τ (y*x) := by
    simp only [τ,LinearMap.smul_apply,N.cyc x y]
  have hu : τ F.p = 1 := inv_mul_cancel₀ hp.ne'
  have he' : τ F.e = r := by
    simp only [τ,LinearMap.smul_apply,smul_eq_mul,← root]
    field_simp
  obtain ⟨T,V,P,hT,hP,_,heq⟩ := model_lift face_corners hN F he hr rp
  obtain ⟨g,hg,hℓ⟩ := residual_free (1-r) (shiftH (polar K)) (shiftN (polar K)) 0 ℓ
  obtain ⟨f,t,μ,δ,K',f',hsel,ht,tp,hK,hf,hd,hlocal⟩ :=
    d T hT P hP (fun i => g (some i))
  have cmp (n : ℕ) := local_comparison hP (tp n) (hlocal n)
  have lim (i j k l) : Tendsto (fun n => polar (K' n) i j k l) atTop
      (𝓝 (polar K i j k l)) := ((hK i j k l).add (hK k l i j)).div_const 2
  obtain ⟨D,G,_,heG,hscore⟩ := transfer_of_comparisons τ cyc F hu he' 1 hc sep hH hη hr rp
    (polar_symm K) ht tp lim hf hd (by
      intro n
      obtain ⟨W,Q,hq,hs,hle⟩ := cmp n
      obtain ⟨h₁,h₂⟩ := pullback_score V F.pp hp P (F.P r) heq c (f' n) (polar (K' n))
      refine ⟨W,Q,hq,hs,?_⟩
      rw [h₁,h₂] at hle
      exact hle)
  refine ⟨residual (1-r) (shiftH (polar K)) (shiftN (polar K)) (fun i => i.elim 0 f),
    ?_,D,G,heG,hscore⟩
  intro i hi
  rw [← hℓ]
  simp only [residual,balance,Option.elim_none,Option.elim_some,hsel i hi,hg]

theorem face_transfer (hc : ∀ i, 0 < c i) (sep : Separated c)
    (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (d : Deformation c (1-r) K S) :
    FaceTransfer (Tested 5) c H η r
      (cutX (shiftH (polar K)) (shiftN (polar K))) (cutY (shiftN (polar K))) S :=
  fun N hn => face_transfer_affine hc sep hH hη hr rp d N (.inl hn)

end SynchronousBinary.Tsirelson.Word.Shift
