import SynchronousBinary.Tsirelson.FlowSectionConvergence
import SynchronousBinary.Tsirelson.FlowSectionPhysical
import SynchronousBinary.Tsirelson.WordShiftOrbit
import SynchronousBinary.Tsirelson.ScalarModel

/-! Uniform section and inverse chart for all tracial auxiliary algebras
along a convergent family of generators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
namespace SynchronousBinary.Tsirelson.Physical.Generators.Converges
open Filter Word.Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {J : Type*} {l : Filter J} {p : J → Block ι} {p₀ : Block ι}
    {g : ∀ a, Generators (p a)} {g₀ : Generators p₀}

private theorem model_nontrivial (N : ScalarTrace.Model) : Nontrivial N.A := by
  refine ⟨1,0,fun e => ?_⟩
  have h := N.one
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem chart_bounds (h : Generators.Converges l g g₀) :
    ∃ H ε K : ℝ, 0 < H ∧ 0 < ε ∧ 1 ≤ K ∧ ∀ᶠ k in l,
      (∀ i, mass ((g k).speed i) * 2 ≤ K) ∧
      ∀ N : ScalarTrace.Model, Forward ((g k).frame N.A) H ε ∧
        Backward ((g k).frame N.A) H ε := by
  obtain ⟨K,hK,hE,hb⟩ := h.bounded
  let L := {k : J // ∀ i, |(p k).w i| ≤ K ∧ mass ((g k).T i) ≤ K ∧
    mass ((g k).U i) ≤ K ∧ mass ((g k).speed i) ≤ K} × ScalarTrace.Model
  let P (j : L) := p j.1.val
  let G (j : L) : Generators (P j) := g j.1.val
  let A (j : L) : Type := j.2.A
  let hn (j : L) : Nontrivial (A j) := model_nontrivial j.2
  have hw (j : L) (i : Fin 4) : |(P j).w i| ≤ K := (j.1.property i).1
  have ht (j : L) (i : Fin 4) : mass ((G j).T i) ≤ K := (j.1.property i).2.1
  have hu (j : L) (i : Fin 4) : mass ((G j).U i) ≤ K := (j.1.property i).2.2.1
  obtain ⟨H,ε,hH,hε,hs⟩ := Word.Shift.chart_bounds
    (varying P G A K hK hw hE ht hu) (varying_orbit P G A K hK hw hE ht hu)
  refine ⟨H,ε,K*2,hH,hε,by linarith,?_⟩
  filter_upwards [hb] with k hk
  exact ⟨fun i => mul_le_mul_of_nonneg_right (hk i).2.2.2 (by norm_num),
    fun N => hs (⟨k,hk⟩, N)⟩

end SynchronousBinary.Tsirelson.Physical.Generators.Converges
