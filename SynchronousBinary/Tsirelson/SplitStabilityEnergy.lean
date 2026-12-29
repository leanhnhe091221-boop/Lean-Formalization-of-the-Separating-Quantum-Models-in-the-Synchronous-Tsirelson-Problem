import SynchronousBinary.Tsirelson.SplitStabilityTrace

/-! The three small relations in the kernel of the shifted cycle.
The first involves exactly the two axes whose difference is corrected
by a partial isometry. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability
open SynchronousBinary.Tsirelson.Split.Cycle

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  {τ : A →ₗ[ℝ] ℝ} {T : Fin 5 → A}

def energy (τ : A →ₗ[ℝ] ℝ) (T : Fin 5 → A) :=
  ∑ i, ∑ j, M i j * τ (T i * T j)

set_option maxHeartbeats 1500000 in
lemma energy_squares (τ : A →ₗ[ℝ] ℝ) (ht : ∀ i, IsSelfAdjoint (T i)) :
    energy τ T =
      φ * err τ (T 0 + (φ-1) • (T 1+T 4)) +
      err τ (T 1 + T 2 - (φ-1) • T 4) +
      (φ-1) * err τ (T 2 + φ • T 3 + T 4) := by
  simp only [energy, Fin.sum_univ_five, err, star_add, star_sub, star_smul, star_trivial,
    fun i => (ht i).star_eq, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, map_smul, smul_eq_mul, map_add, map_sub]
  simp (config := { decide := true }) [M_apply]
  ring_nf
  simp only [φ_sq,φ_cube]
  ring

lemma energy_relations (h : TraceLaws τ) (ht : ∀ i, IsSelfAdjoint (T i))
    {e : ℝ} (he : energy τ T ≤ e) :
    err τ (T 1 + T 4 + φ • T 0) ≤ 2*e ∧
    err τ (T 1 + T 2 - (φ-1) • T 4) ≤ e ∧
    err τ (T 2 + φ • T 3 + T 4) ≤ 2*e := by
  rw [energy_squares τ ht] at he
  let Z := T 0 + (φ-1) • (T 1+T 4)
  have hz : T 1 + T 4 + φ • T 0 = φ • Z := by
    have hp : φ * (φ-1) = 1 := by linarith only [φ_sq]
    rw [show φ • Z = _ from smul_add φ (T 0) ((φ-1) • (T 1+T 4)),
      smul_smul,hp,one_smul,add_comm]
  rw [hz,err_smul]
  have ha := h.pos Z
  have hb := h.pos (T 1 + T 2 - (φ-1) • T 4)
  have hc := h.pos (T 2 + φ • T 3 + T 4)
  have hd := mul_nonneg (show 0 ≤ φ-1-1/2 by linarith [φ_large]) hc
  have hp := mul_nonneg (show 0 ≤ φ-1 by linarith [φ_large]) ha
  change φ * err τ Z + _ + _ ≤ e at he
  rw [φ_sq]
  refine ⟨?_,?_,?_⟩ <;> linarith only [he, ha, hb, hc, hd, hp]

end SynchronousBinary.Tsirelson.Split.Stability
