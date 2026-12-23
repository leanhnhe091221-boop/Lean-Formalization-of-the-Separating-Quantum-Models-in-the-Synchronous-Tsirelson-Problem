import SynchronousBinary.Six.Analysis.SixTestedClock

/-! A common sequence of exact matrix-clock models for a fixed source, with
vanishing penalty and a one-sided limit for its cubic score. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel} {γ r d v u κ a b : ℝ}
variable {φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M} {π : Option I ≃ Option I} {x : I → Coeff N} {bit : Option I → Coeff N}

theorem SourceClock.test_sequence (A : SourceClock φ π x bit γ r d) (eq : qa (Fin 6)=qc (Fin 6))
    (ht : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z) (hp : ∀ i,0≤x i) (hs : ∀ i,(spectrum ℝ (x i)).Finite) (bp : ∀ i,IsStarProjection (bit i))
    (cm : ∀ o,Commute (level x o) (bit o)) (hg : 1<γ) (hr : 0<r) (r1 : r<1) (d0 : 0<d) (d1 : d<1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o) (v0 : 0<v) (v1 : v<1) (choice : u*d= -(v*(1-v))*γ⁻¹) :
    ∃ C : ℕ → MatrixClock γ r d (Fintype.card (Site I):ℝ)⁻¹, (∀ n,Rows.Observed A.G (C n).G) ∧
      Tendsto (fun n => (C n).G.penalty) atTop (𝓝 0) ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n,A.G.cubicScore v u κ a b≤(C n).G.cubicScore v u κ a b+err n := by
  let t (n : ℕ) := (1:ℝ)/(n+1)
  let q := eBound d (frameBound d v u κ a b); let L := replacementBound d v u κ a b r
  let H := 2*cubicBound d v u κ a b+2*|L|; let w := v^2*(1-r^2)
  have w0 : 0<w := mul_pos (sq_pos_of_pos v0) (sub_pos.mpr (pow_lt_one₀ hr.le r1 (by decide : (2:ℕ)≠0)))
  have st : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun i => q*t i^2) atTop (𝓝 0) := by simpa only [zero_pow (by decide : 2≠0),mul_zero] using (st.pow 2).const_mul q
  have e := (st.eventually (gt_mem_nhds d0)).and ((sq.eventually (gt_mem_nhds (half_pos d0))).and (sq.eventually (gt_mem_nhds (half_pos hr))))
  obtain ⟨k,hk⟩ := eventually_atTop.mp e
  have existsC (n : ℕ) := A.test_at_scale eq ht hp hs bp cm hg hr r1 d1 rng rec (t := t (n+k)) (by dsimp [t]; positivity)
    (hk _ (Nat.le_add_left k n)).1 v0 v1 choice (hk _ (Nat.le_add_left k n)).2.1.le (hk _ (Nat.le_add_left k n)).2.2.le
  choose C ob pos bound cubic using existsC
  have shift : Tendsto (fun n : ℕ=>n+k) atTop atTop := tendsto_atTop.mpr (fun b=> (eventually_ge_atTop b).mono (fun n hn=>hn.trans (Nat.le_add_right n k)))
  have eps := st.comp shift
  refine ⟨C,ob,?_,fun n=>2*L*t (n+k),?_,cubic⟩
  · apply squeeze_zero pos (g := fun n=>t (n+k)*(H/w))
    · intro n; rw [←mul_div_assoc]; apply (le_div_iff₀ w0).mpr; exact (mul_comm _ w).le.trans (bound n)
    · simpa only [Function.comp_apply,zero_mul] using eps.mul_const (H/w)
  · simpa only [Function.comp_apply,mul_zero] using eps.const_mul (2*L)

end SynchronousBinary.Six.Front
