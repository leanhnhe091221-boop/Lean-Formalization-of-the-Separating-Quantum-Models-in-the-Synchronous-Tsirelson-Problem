import SynchronousBinary.Tsirelson.Moments
import SynchronousBinary.VonNeumannCStarOrder
import Mathlib.Topology.Sequences

/-! Passage from (12.2) to (13.2) for actual projection moments. The hypotheses
are the transfer of the response matrices and their first-order expansion.
The scalar-sum constraint is imposed in the limiting tracial realization. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology
open scoped ComplexOrder

variable {d : ℕ}
abbrev Data (d : ℕ) := Moments (Fin d)

def lin (b : Fin d → ℝ) (m : Data d) : ℝ := ∑ i, b i * m i i
def quad (A m : Data d) : ℝ := ∑ i, ∑ j, A i j * m i j

def loss (η : ℝ) (m : Data d) : ℝ :=
  (∑ i, ∑ j, m i j) - 2 * η * (∑ i, m i i) + η ^ 2

def ScalarSum (η : ℝ) (m : Data d) : Prop :=
  ∃ r : NormalTracialRealization m,
    (∑ i, r.projections i) = (η : ℂ) • (1 : r.algebra.toStarSubalgebra)

theorem loss_eq (η : ℝ) {m : Data d} (r : NormalTracialRealization m) :
    let Z := (∑ i, r.projections i) - (η : ℂ) • (1 : r.algebra.toStarSubalgebra)
    loss η m = (r.trace (star Z * Z)).re := by
  let S := ∑ i, r.projections i
  have hs : star S = S := by
    simp only [S, star_sum, fun i => (r.isProjection i).isSelfAdjoint.star_eq]
  have h₁ : (r.trace S).re = ∑ i, m i i := by
    simp only [S, map_sum, Complex.re_sum, r.moments,
      fun i => (r.isProjection i).isIdempotentElem.eq]
  have h₂ : (r.trace (S*S)).re = ∑ i, ∑ j, m i j := by
    simp only [S, Finset.sum_mul_sum, map_sum, Complex.re_sum, r.moments]
  change loss η m = (r.trace (star (S - (η : ℂ) • 1) * (S - (η : ℂ) • 1))).re
  rw [star_sub, hs, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  simp only [loss, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    map_sub, map_smul, r.normalized, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, h₁, h₂]
  ring

theorem loss_nonneg (η : ℝ) {m : Data d} (hm : m ∈ D d) : 0 ≤ loss η m := by
  obtain ⟨r⟩ := hm
  rw [loss_eq η r]
  exact (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg _))).1

theorem loss_zero_iff (η : ℝ) {m : Data d} (hm : m ∈ D d) :
    loss η m = 0 ↔ ScalarSum η m := by
  constructor
  · obtain ⟨r⟩ := hm
    intro h
    refine ⟨r, sub_eq_zero.mp (r.faithful _ (Complex.ext ?_ ?_))⟩
    · exact (loss_eq η r).symm.trans h
    · exact (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg _))).2.symm
  · rintro ⟨r,hr⟩
    simp [loss_eq η r, hr]

theorem ScalarSum.rows {η : ℝ} {m : Data d} (h : ScalarSum η m) (i : Fin d) :
    ∑ j, m i j = η * m i i := by
  obtain ⟨r,hr⟩ := h
  simp only [r.moments, ← Complex.re_sum, ← map_sum, ← Finset.mul_sum, hr, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul, Complex.re_ofReal_mul, (r.isProjection i).isIdempotentElem.eq]

theorem ScalarSum.symm {η : ℝ} {m : Data d} (h : ScalarSum η m) (i j : Fin d) :
    m i j = m j i := by
  obtain ⟨r,_⟩ := h
  rw [r.moments, r.moments, r.cyclic]

theorem scalar_sum_correction {η : ℝ} {m : Data d} (hm : ScalarSum η m)
    (a : Fin d → ℝ) : quad (fun i j => a i + a j) m = lin (fun i => 2*η*a i) m := by
  have e : (∑ i, ∑ j, a j * m i j) = ∑ i, ∑ j, a i * m i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hm.symm j i]
  simp only [quad, add_mul, Finset.sum_add_distrib, e]
  simp only [← Finset.mul_sum, hm.rows, lin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Transfer of (12.2) for every linear perturbation. -/
def Transfers (A : Data d) : Prop :=
  ∀ (l : Fin d → ℝ) (m : Data d), m ∈ D d →
    ∃ p : Data d, MatrixApproximable p ∧
      lin l p - quad A p / 2 ≤ lin l m - quad A m / 2

/-- Model comparison on the scalar face (13.2). -/
def FaceTransfers (M : Data d) : Prop :=
  ∀ (η : ℝ) (l : Fin d → ℝ) (m : Data d), ScalarSum η m →
    ∃ p : Data d, MatrixApproximable p ∧ ScalarSum η p ∧
      quad M p + lin l p ≤ quad M m + lin l m

theorem FaceTransfers.congr {M N : Data d} (h : FaceTransfers M)
    (hcontrast : ∀ i j, M i i + M j j - 2*M i j = N i i + N j j - 2*N i j) :
    FaceTransfers N := by
  intro η l m hm
  let a (i : Fin d) := (N i i - M i i)/2
  let b (i : Fin d) := 2*η*a i + l i
  obtain ⟨p,hp,hp',he⟩ := h η b m hm
  have eq (u : Data d) (hu : ScalarSum η u) :
      quad N u + lin l u = quad M u + lin b u := by
    have hc : quad N u = quad M u + quad (fun i j => a i + a j) u := by
      simp only [quad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul]
      exact congrArg (· * u i j) (by unfold a; linarith [hcontrast i j])
    rw [hc, scalar_sum_correction hu, add_assoc]
    simp [lin, b, add_mul, Finset.sum_add_distrib]
  exact ⟨p,hp,hp',by rwa [eq _ hp', eq _ hm]⟩

/-- The constant term of (13.3), extended by zero on constant vectors. -/
def centered (d : ℕ) : Data d := fun i j => (if i = j then 1 else 0) - 1 / d

theorem penalized_identity (η ε : ℝ) (l : Fin d → ℝ) (A B : Data d)
    (h : ∀ i j, A i j = centered d i j - ε * B i j) (m : Data d) :
    2 * (lin (fun i => (1 - 2*η / d + ε * l i) / 2) m - quad A m / 2) + η^2 / d =
      loss η m / d + ε * (quad B m + lin l m) := by
  have hq : quad A m = (∑ i, m i i) - (∑ i, ∑ j, m i j) / d - ε * quad B m := by
    simp only [quad, h, centered, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    ring
  have hl : 2 * lin (fun i => (1 - 2*η / d + ε * l i) / 2) m =
      (1-2*η/d) * (∑ i, m i i) + ε * lin l m := by
    simp only [lin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq, mul_sub, hl, loss]
  ring

def combined (l : Fin d → ℝ) (C p : Data d) := quad C p + lin l p

theorem one_step {η ε : ℝ} {A B : Data d} (l : Fin d → ℝ)
    (ha : ∀ i j, A i j = centered d i j - ε * B i j)
    (ht : Transfers A) {m : Data d} (hm : ScalarSum η m) :
    ∃ p : Data d, MatrixApproximable p ∧
      loss η p / d + ε * combined l B p ≤ ε * combined l B m := by
  have hD : m ∈ D d := ⟨hm.choose⟩
  have hm0 : loss η m = 0 := (loss_zero_iff η hD).mpr hm
  obtain ⟨p, hmat, he⟩ := ht (fun i => (1 - 2*η/d + ε*l i)/2) m hD
  have hi := add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (η^2 / d))
  rw [penalized_identity η ε l A B ha p, penalized_identity η ε l A B ha m,
    hm0, zero_div, zero_add] at hi
  exact ⟨p,hmat,hi⟩

theorem combined_limit (l : Fin d → ℝ) {B p : ℕ → Data d} {M q : Data d}
    (hb : Tendsto B atTop (𝓝 M)) (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => combined l (B n) (p n)) atTop (𝓝 (combined l M q)) := by
  unfold combined quad lin
  have hq i j := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp i) j
  have hm i j := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hb i) j
  exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hm i j).mul (hq i j)).add (tendsto_finsetSum _ fun i _ => (hq i i).const_mul (l i))

theorem transfer_first_variation (hd : 0 < d)
    (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (A B : ℕ → Data d) (M : Data d)
    (ha : ∀ n i j, A n i j = centered d i j - ε n * B n i j)
    (hb : Tendsto B atTop (𝓝 M)) (ht : ∀ n, Transfers (A n)) :
    FaceTransfers M := by
  intro η l m hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have step (n : ℕ) := one_step l (ha n) (ht n) hm
  choose p hmat he using step
  have compact : IsCompact {p : Data d | MatrixApproximable p} := matrixApproximable_isCompact
  obtain ⟨q,hq,φ,hφ,hlim⟩ := compact.tendsto_subseq (x := p) hmat
  have adm (u : Data d) (hu : MatrixApproximable u) : u ∈ D d :=
    (binary_commuting_iff u).mp (Cqa_sub_Cqc d ((binary_approx_iff u).mpr hu))
  have hn n := loss_nonneg η (adm (p n) (hmat n))
  have hi n : combined l (B n) (p n) ≤ combined l (B n) m := by
    apply le_of_mul_le_mul_left _ (hp n)
    exact (le_add_of_nonneg_left (div_nonneg (hn n) hd'.le)).trans (he n)
  have hb' := hb.comp hφ.tendsto_atTop
  have hL := combined_limit l hb' hlim
  have hR := combined_limit l hb' (tendsto_const_nhds (x := m))
  refine ⟨q,hq,(loss_zero_iff η (adm q hq)).mp ?_,
    le_of_tendsto_of_tendsto' hL hR (fun n => hi (φ n))⟩
  have lc : Continuous (loss η (d := d)) := by unfold loss; fun_prop
  have hε' := hε.comp hφ.tendsto_atTop
  have hzero := le_of_tendsto_of_tendsto'
    ((((lc.tendsto _).comp hlim).div_const (d:ℝ)).add (hε'.mul hL))
    (hε'.mul hR) (fun n => he (φ n))
  rw [zero_mul, zero_mul, add_zero, div_le_iff₀ hd', zero_mul] at hzero
  exact le_antisymm hzero (loss_nonneg η (adm q hq))

end SynchronousBinary.Tsirelson.Response
