import SynchronousBinary.Tsirelson.FlowSectionExponential

/-! The exponential inverse chart has uniform radii and the same
first variation as the section used in the energy estimates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology NormedSpace
open scoped ENNReal
set_option maxHeartbeats 750000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]
  [∀ j, CompleteSpace (A j)] (D : Varying A)
open Family (component)

omit [∀ j, StarRing (A j)] [∀ j, NormedStarGroup (A j)] in
theorem exp_ev (j : ι) (x : lp A ∞) : exp x j = exp (x j) := by
  let +nondep : NormedAlgebra ℚ (lp A ∞) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (A j) := .restrictScalars ℚ ℝ _
  let r : lp A ∞ →+* A j :=
    { toFun X := X j
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact map_exp r (lp.evalCLM ℝ A ∞ j).continuous x

/-- Simultaneous conjugation by the exponential of a small skew-adjoint
element with zero partial trace. -/
def ExpInverse (l : ∀ j, Fin 4 → A j → A j) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ Y : Fin 4 → A j,
    (∀ i, ‖Y i - (D.F j).s i‖ < δ) →
    (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
    ∃ x g : A j, ‖x‖ < ε ∧ ‖g‖ < ε ∧ star x = x ∧ (D.F j).E x = 0 ∧
      star g = -g ∧ (D.F j).E g = 0 ∧ ∀ i, Y i = exp g * l j i x * exp (-g)

theorem local_exp [DecidableEq ι] (L : Fin 4 → lp A ∞ → lp A ∞)
    (he : ∀ᶠ x in 𝓝 (0:lp A ∞), D.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∀ j, ∑ i, (D.F j).w i • L i x j = (D.F j).b • (1:A j) + x j)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in 𝓝 D.s,
      (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
      ∃ x g : lp A ∞, ‖x‖ < ε ∧ ‖g‖ < ε ∧ star x = x ∧ D.E x = 0 ∧
        star g = -g ∧ D.E g = 0 ∧ ∀ i, Y i = exp g * L i x * exp (-g)) :
    D.ExpInverse (component L) := by
  let +nondep : NormedAlgebra ℚ (lp A ∞) := .restrictScalars ℚ ℝ _
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hc (min ε r) (lt_min hε hr))
  refine ⟨δ,hδ,fun j Y hY hsy => ?_⟩
  have hmem : D.embedTuple j Y ∈ Metric.ball D.s δ := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    intro i
    rw [Pi.sub_apply, embedTuple, add_sub_cancel_left,
      lp.norm_single (by simp : (0 : ENNReal) < ∞)]
    exact hY i
  obtain ⟨X,G,hX,hG,hXs,hE,hGs,hG0,hy⟩ := hu hmem (D.embedTuple_syms j Y hsy)
  have hXr : X ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp hX).2
  have hU : star (exp G) * exp G = 1 :=
    (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint
      (skewAdjoint.mem_iff.mpr hGs))).1
  have hs : X = lp.single ∞ j (X j) := by
    apply D.supported (L := fun i => L i X) (hr' hXr hE hXs).2 hU
    intro k hk i
    have e := hy i
    rw [←hGs, ←star_exp] at e
    exact (congrArg (fun z : lp A ∞ => z k) e.symm).trans (D.embedTuple_ne j Y i hk)
  refine ⟨X j,G j,(lp.norm_apply_le_norm ENNReal.top_ne_zero X j).trans_lt
    (lt_min_iff.mp hX).1,
    (lp.norm_apply_le_norm ENNReal.top_ne_zero G j).trans_lt (lt_min_iff.mp hG).1,
    congrArg (fun z : lp A ∞ => z j) hXs, congrArg (fun z : lp A ∞ => z j) hE,
    congrArg (fun z : lp A ∞ => z j) hGs, congrArg (fun z : lp A ∞ => z j) hG0,?_⟩
  intro i
  change Y i = exp (G j) * L i (lp.single ∞ j (X j)) j * exp ((-G) j)
  rw [← hs,←exp_ev j G,←exp_ev j (-G)]
  exact (D.embedTuple_self j Y i).symm.trans (congrArg (fun z : lp A ∞ => z j) (hy i))

theorem uniform_exp_chart [∀ j, StarModule ℝ (A j)]
    (ho : ∀ j, (D.F j).OrbitExact) (k : ℕ) :
    ∃ (l : ∀ j, Fin 4 → A j → A j) (r K H : ℝ),
      0 < r ∧ 0 < K ∧ 0 < H ∧ D.SectionBounds l k r K H ∧ D.ExpInverse l := by
  classical
  obtain ⟨L,h0,ha,hd,he⟩ := D.section_exists
  obtain ⟨r,K,H,hr,hK,hH,hb⟩ := D.bounds_of_section k L h0 ha hd he
  refine ⟨component L,r,K,H,hr,hK,hH,hb,?_⟩
  exact D.local_exp L he (D.exp_chart L ho h0 ha hd he)

end SynchronousBinary.Tsirelson.Response.Flow.Varying
