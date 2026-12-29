import SynchronousBinary.Tsirelson.GapIndependentEigenScale
import SynchronousBinary.Tsirelson.PermuteRatio

/-! Simultaneous dilation of the real spectrum and the two coefficient
tables in Proposition 9.2. The two tables need only be algebraic after
division by the common scale. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
set_option maxHeartbeats 350000

theorem ratio_scale {n : ℕ} (q : Rigid.Weights n) (x : Fin 8 → ℝ)
    (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (m : Rigid.Site n → ℝ) (b : Rigid.Site n → Rigid.Site n → ℝ)
    (hm : ∀ i, IsAlgebraic (normalizedField x) (m i / x 3))
    (hb : ∀ i j, IsAlgebraic (normalizedField x) (b i j / x 3)) :
    Permute.RatioScale (eigen q x) m b := by
  let K := normalizedField x
  let A := algebraicClosure K ℝ
  have hz : Transcendental A (x 3) :=
    (Algebra.IsAlgebraic.transcendental_iff K A).mp (normalized_transcendental x hx)
  let I := Rigid.Site n
  let u : I ⊕ I ⊕ I × I → ℝ := Sum.elim (eigen q x) (Sum.elim m (Function.uncurry b))
  have hu (i) : u i / x 3 ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    rcases i with i|i|⟨i,j⟩
    · change IsAlgebraic K (eigen q x i / x 3)
      rw [div_eq_mul_inv,mul_comm]
      exact normalized_eigen q x h hx i
    · exact hm i
    · exact hb i j
  have hfac (i) : ∃ c : A, u i = algebraMap A ℝ c * x 3 :=
    ⟨⟨_,hu i⟩,(div_mul_cancel₀ (u i) (hx.ne_zero 3)).symm⟩
  intro t ht
  obtain ⟨L,s,hs,σ,hσ⟩ := scale_over hz u hfac t ht
  exact ⟨L,fun i => s (.inl i),fun i => s (.inr (.inl i)),
    fun i j => s (.inr (.inr (i,j))),fun i => hs (.inl i),fun i => hs (.inr (.inl i)),
    fun i j => hs (.inr (.inr (i,j))),σ,fun i => hσ (.inl i),fun i => hσ (.inr (.inl i)),
    fun i j => hσ (.inr (.inr (i,j)))⟩

end SynchronousBinary.Tsirelson.AppendixA
