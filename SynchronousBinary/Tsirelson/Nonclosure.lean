import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.Tsirelson.NonclosureMatrix
import SynchronousBinary.Tsirelson.NonclosureFinite
import SynchronousBinary.SynchronousTracialCharacterization

/-! The first strict inclusion in Theorem 1.1 for five questions.
We prove the nonclosure result cited in the paper directly. Compactness
transfers the scalar-sum moment equations from rational to real parameters.
The irrational equations are incompatible even with a weighted sum of
finite-dimensional traces. -/

noncomputable section
namespace SynchronousBinary.Tsirelson
open Filter Topology QuantumCorrelations

theorem five_limit_moments {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ m : Moments (Fin 5), MatrixApproximable m ∧
      ∑ i, m i i = 2 + x ∧ ∑ i, ∑ j, m i j = (2 + x) ^ 2 := by
  let f (m : Moments (Fin 5)) := (∑ i, m i i, ∑ i, ∑ j, m i j)
  have hf : Continuous f := by unfold f; fun_prop
  have hs := (matrixApproximable_isCompact.image hf).isClosed
  change ∃ m, MatrixApproximable m ∧ ((f m).1 = 2 + x ∧ (f m).2 = (2 + x) ^ 2)
  suffices h : (2 + x, (2 + x) ^ 2) ∈ f '' {m | MatrixApproximable m} by
    obtain ⟨m, hm, he⟩ := h
    exact ⟨m, hm, Prod.mk.inj he⟩
  let a (d : ℕ) := 2 + (⌊x * d⌋₊ : ℝ) / d
  have ha : Tendsto a atTop (𝓝 (2 + x)) := tendsto_const_nhds.add
    ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop)
  apply hs.mem_of_tendsto (ha.prodMk_nhds (ha.pow 2))
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk : ⌊x * d⌋₊ < d := (Nat.floor_lt (by positivity)).mpr
    (by simpa using mul_lt_mul_of_pos_right hx' hd')
  obtain ⟨m, hm, h1, h2⟩ := five_rational_moments _ _ hk
  exact ⟨m, matrixRealizable_approximable _ hm, Prod.ext h1 h2⟩

theorem five_nonclosure_moments : ∃ m ∈ closure (Dfin 5), m ∉ Dfin 5 := by
  obtain ⟨x, hi, h0, h1⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm, hdiag, hsum⟩ := five_limit_moments h0.le h1
  refine ⟨m, ?_, fun h => no_finite_irrational h hdiag hsum (by simpa using hi.natCast_add 2)⟩
  unfold Dfin
  rw [finite_normal_tracial_moment_set_eq, finite_tracial_closure_eq_matrix_closure]
  exact (matrixApproximable_iff_mem_closure _).mp hm

theorem five_nonclosure : Cq 5 ⊂ Cqa 5 := by
  refine ⟨fun _ h => ⟨subset_closure h.1, h.2⟩, ?_⟩
  intro h
  obtain ⟨m, hm, hn⟩ := five_nonclosure_moments
  obtain ⟨hq, hqa, _⟩ := synchronous_tracial_characterization (ι := Fin 5)
  obtain ⟨p, hp, rfl⟩ := hqa.surjOn hm
  exact hn (hq.mapsTo (h hp))

end SynchronousBinary.Tsirelson
