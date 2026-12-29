import SynchronousBinary.Tsirelson.WordGeneratorSpectralNormalized

/-! Dilation of the simultaneous root and coefficient data with
arbitrary labels for the eigenspaces. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Generator Physical Shift AppendixA Permute
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

theorem ratioScale_of_normalized {ι : Type*} {x : Fin 8 → ℝ}
    {r m : ι → ℝ} {b : ι → ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (hr : ∀ i, IsAlgebraic (normalizedField x) (r i / x 3))
    (hm : ∀ i, IsAlgebraic (normalizedField x) (m i / x 3))
    (hb : ∀ i j, IsAlgebraic (normalizedField x) (b i j / x 3)) :
    RatioScale r m b := by
  intro t ht
  obtain ⟨L,σ,_,hscale⟩ := fixed_scale x hx t ht
  have h (u : ℝ) (hu : IsAlgebraic (normalizedField x) (u / x 3)) :
      ∃ y : L, (y : ℝ) = u ∧ σ y = (t:L)*y := by
    apply hscale
    rw [mul_comm,← div_eq_mul_inv]
    exact mem_algebraicClosure_iff.mpr hu
  choose s hs hσ using fun i => h _ (hr i)
  choose a ha hτ using fun i => h _ (hm i)
  choose B hB hρ using fun i j => h _ (hb i j)
  exact ⟨L,s,a,B,hs,ha,hB,σ,hσ,hτ,hρ⟩

private theorem mixed_algebraic {K : IntermediateField ℚ ℝ} {a b c : ℝ}
    (ha : IsAlgebraic K (a / c)) (hb : IsAlgebraic K (b / c)) :
    IsAlgebraic K ((-2 * a - 2 * b) / c) := by
  rw [sub_div,mul_div_assoc,mul_div_assoc]
  let L := algebraicClosure K ℝ
  have h2 : (2 : ℝ) ∈ L := by simp
  exact mem_algebraicClosure_iff.mp (L.sub_mem
    (L.mul_mem (L.neg_mem h2) (mem_algebraicClosure_iff.mpr ha))
    (L.mul_mem h2 (mem_algebraicClosure_iff.mpr hb)))

theorem ratioScale {n : ℕ} {q : Weights n} {x : Fin 8 → ℝ} {r : Site n → ℝ} {U : Rigid.Mat n}
    (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hr : RootList n x r) (hi : Function.Injective r)
    (hu : U * Uᵀ = 1) (hd : physicalK q (pad8 x) * U = U * diagonal r)
    (o : Site n) :
    let A := B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))
    RatioScale r (fun i => M A U o i i) (fun i j => -2 * M A U o i j - 2 * R A U o i j) := by
  have hm := normalized_MR h hx hr hi hu hd o
  refine ratioScale_of_normalized hx ?_ (fun i => (hm i i).1)
    (fun i j => mixed_algebraic (hm i j).1 (hm i j).2)
  intro i
  rw [div_eq_mul_inv,mul_comm]
  exact normalized_root (hx.ne_zero 3) (Fin.val : Site n → ℕ) (2*n+1) _ (hr i)

end SynchronousBinary.Tsirelson.Word.Rotation
