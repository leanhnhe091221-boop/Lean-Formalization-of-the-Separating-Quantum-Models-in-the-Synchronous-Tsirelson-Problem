import SynchronousBinary.Six.Clocks.SixRotationMatrix

/-! Passing the sharp rotation estimate through a strict threshold. In particular
`resonance_gap` gives actual parameters for which the squared-distance/absolute-
value comparison fails (in the equivalent projection-test formulation). -/
noncomputable section
namespace SynchronousBinary.Six
open Rotation MatrixAnalysis Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem Rotation.ResonanceComparison.quotient (h : ResonanceComparison) : QuotientComparison := by
  intro I _ a b f ord l r M F p hp B lt
  classical
  let τ := realPartTrace M.trace.toLinearMap
  have tr (x y) : τ (x*y)=τ (y*x) := congrArg Complex.re (M.cyclic x y)
  have ct : Continuous τ := Complex.continuous_re.comp (map_continuous M.trace)
  obtain ⟨c,u,v,dc,pos,sym,sep⟩ := exists_rotation_cost a b ord
  let target := partitionScore τ F p (quotientWeight a b f) l r
  let mid := (B+target)/2
  change B < target at lt
  have hm : B < mid := by dsimp [mid]; linarith
  have mt : mid < target := by dsimp [mid]; linarith
  obtain ⟨E,lim⟩ := source_rotations τ tr ct F p hp a b f l r ord c sym
  obtain ⟨C,_,upper⟩ := uniform_rotated_upper a b f l r ord c dc pos sym mid
  let L := 𝓝[>] (0:ℝ)
  have beats : ∀ᶠ s in L, mid < crossCost τ F (E s) p c f s+marginal τ F p l r := lim.eventually (lt_mem_nhds mt)
  have small : ∀ᶠ s in L, s*C < mid-B := by
    have hc : ContinuousAt (fun s : ℝ => s*C) 0 := by fun_prop
    apply (hc.tendsto.mono_left (nhdsWithin_le_nhds : L ≤ 𝓝 0)).eventually (p := fun y => y < mid-B)
    exact gt_mem_nhds (by simpa only [zero_mul] using sub_pos.mpr hm)
  have all : ∀ᶠ s in L, 0<s ∧ mid < crossCost τ F (E s) p c f s+marginal τ F p l r ∧ s*C < mid-B := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),beats,small] with s sp sb sm; exact ⟨sp,sb,sm⟩
  obtain ⟨s,sp,sb,sm⟩ := all.exists
  have src := mixedScore_rotation τ tr F (E s) p hp a b f l r c dc u v sep s sp.ne'
  obtain ⟨d,hd,F',E',P,hP,compare⟩ := h I I a _ _ b _ _ M F (E s) p hp (s^2*mid)
    (src ▸ mul_lt_mul_of_pos_left sb (sq_pos_of_pos sp))
  have eqm := mixedScore_rotation (mTrace d) (matrixTraceReal_mul_comm d) F' E' P hP a b f l r c dc u v sep s sp.ne'
  rw [eqm] at compare
  have midlt := (mul_lt_mul_iff_right₀ (sq_pos_of_pos sp)).mp compare
  refine ⟨d,hd,F',P,hP,?_⟩
  linarith only [upper hd F' E' P hP sp midlt.le, midlt, sm]

/-- There is an unconditional strict gap for a real resonance score of two
finite PVMs. No inference from equality at six has been used here. -/
theorem resonance_gap : ¬ ResonanceComparison := fun h => not_quotientComparison h.quotient

end SynchronousBinary.Six
